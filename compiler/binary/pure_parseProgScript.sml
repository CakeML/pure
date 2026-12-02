(*
  Translation of PureLang parser
 *)
Theory pure_parseProg
Ancestors
  pure_typing pure_backendProg pureParse
Libs
  basis

val _ = translation_extends "pure_backendProg";

val _ = (max_print_depth := 1000);

(*-----------------------------------------------------------------------*
   code for fetching definitions automatically
 *-----------------------------------------------------------------------*)

val RW = REWRITE_RULE
val RW1 = ONCE_REWRITE_RULE
fun list_dest f tm =
  let val (x,y) = f tm in list_dest f x @ list_dest f y end
  handle HOL_ERR _ => [tm];
val dest_fun_type = dom_rng
val mk_fun_type = curry op -->;
fun list_mk_fun_type [ty] = ty
  | list_mk_fun_type (ty1::tys) =
      mk_fun_type ty1 (list_mk_fun_type tys)
  | list_mk_fun_type _ = fail()

val _ = add_preferred_thy "-";

Theorem NOT_NIL_AND_LEMMA:
   (b <> [] /\ x) = if b = [] then F else x
Proof
  Cases_on `b` THEN FULL_SIMP_TAC std_ss []
QED

val extra_preprocessing = ref [MEMBER_INTRO,MAP];

fun def_of_const tm = let
  val res = dest_thy_const tm handle HOL_ERR _ =>
              failwith ("Unable to translate: " ^ term_to_string tm)
  val name = (#Name res)
  fun def_from_thy thy name =
    DB.fetch thy (name ^ "_pmatch") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_def") handle HOL_ERR _ =>
    DB.fetch thy (name ^ "_DEF") handle HOL_ERR _ =>
    DB.fetch thy name
  val def = def_from_thy "termination" name handle HOL_ERR _ =>
            def_from_thy (#Thy res) name handle HOL_ERR _ =>
            failwith ("Unable to find definition of " ^ name)
  val def = def |> RW (!extra_preprocessing)
                |> CONV_RULE (DEPTH_CONV BETA_CONV)
                |> SIMP_RULE bool_ss [IN_INSERT,NOT_IN_EMPTY]
                |> REWRITE_RULE [NOT_NIL_AND_LEMMA]
  in def end

val _ = (find_def_for_const := def_of_const);

(*-----------------------------------------------------------------------*
   lexer
 *-----------------------------------------------------------------------*)

val r = translate pure_lexer_implTheory.num_from_dec_string_alt_def;
val r = translate pure_lexer_implTheory.num_from_hex_string_alt_def;

Theorem l2n_side:
  ∀b a. a ≠ 0 ⇒ l2n_side a b
Proof
  Induct>>
  rw[Once (fetch"-""l2n_side_def")]
QED

val _ = update_precondition l2n_side;

val num_from_dec_string_alt_side = Q.prove(`
  ∀x. num_from_dec_string_alt_side x ⇔ T`,
  simp[Once (fetch"-""num_from_dec_string_alt_side_def")]>>
  strip_tac>>CONJ_TAC
  >-
    simp[Once (fetch"-""s2n_side_def"),l2n_side]
  >>
    simp[Once (fetch"-""unhex_alt_side_def"),Once (fetch"-""unhex_side_def"),
         isDigit_def,isHexDigit_def]>>Cases>>
    fs[ORD_CHR]>>
    strip_tac>>
    fs[]) |> update_precondition;

val num_from_hex_string_alt_side = Q.prove(`
  ∀x. num_from_hex_string_alt_side x ⇔ T`,
  simp[Once (fetch"-""num_from_hex_string_alt_side_def")]>>
  strip_tac>>CONJ_TAC
  >-
    simp[Once (fetch"-""s2n_side_def"),l2n_side]
  >>
    simp[Once (fetch"-""unhex_alt_side_def"),Once (fetch"-""unhex_side_def"),
         isDigit_def,isHexDigit_def]>>Cases>>
    fs[ORD_CHR]>>
    strip_tac>>
    fs[]) |> update_precondition;

val r = translate pure_lexer_implTheory.read_string_def;

val r = translate EL;

val el_side = Q.prove(`
  ∀x l.
  el_side x l ⇔ x < LENGTH l`,
  Induct_on ‘x’ \\ Cases_on ‘l’ \\ simp [Once (fetch"-""el_side_def")])
  |> update_precondition;

Theorem and_to_if[local]:
  (xs ≠ [] ∧ c ⇔ if xs = [] then F else c) ∧
  ((b ⇒ c) ⇔ if b then c else T)
Proof
  Cases_on ‘xs = []’ \\ fs []
  \\ Cases_on ‘b’ \\ fs []
QED

val r = translate (pure_lexer_implTheory.next_sym_alt_def |> RW [and_to_if]);

Theorem read_while_thm'[local]:
  ∀cs s cs' s'. read_while P cs s = (s', cs') ⇒ STRLEN s' ≥ STRLEN s
Proof
  Induct >> rw[] >>
  gvs[pure_lexer_implTheory.read_while_def, IMPLODE_EXPLODE_I] >>
  gvs[AllCaseEqs()] >> last_x_assum drule >> simp[]
QED

val next_sym_alt_side = Q.prove(`
  ∀x l. next_sym_alt_side x l ⇔ T`,
  ho_match_mp_tac pure_lexer_implTheory.next_sym_alt_ind>>rw[]>>
  simp[Once (fetch"-""next_sym_alt_side_def"),num_from_dec_string_alt_side,
       num_from_hex_string_alt_side] >>
  rw[] >> gvs[pure_lexer_implTheory.read_while_def] >>
  imp_res_tac read_while_thm' >> gvs[]) |> update_precondition;

val r = translate pure_lexer_implTheory.lexer_fun_def;

val _ = (length (hyp r) = 0) orelse fail (); (* no side conditions *)

(*-----------------------------------------------------------------------*
   PEG parser (string_to_cst)
 *-----------------------------------------------------------------------*)

val _ = register_type “:expAST”;

val r = translate listTheory.LIST_REL_def;
val r = translate purePEGTheory.mktoklf_def;

val r = translate (def_of_const ``validAddSym``);

Theorem validaddsym_side_lemma[local]:
  ∀x. validaddsym_side x = T
Proof
  simp[fetch "-" "validaddsym_side_def"]
QED

val _ = update_precondition validaddsym_side_lemma;

Theorem locnle:
  locnle x y =
    case (x,y) of
    | (UNKNOWNpt,_) => T
    | (_,EOFpt) => T
    | (POSN x1 x2,POSN y1 y2) => ((x1 < y1) ∨ (x1 = y1) ∧ (x2 ≤ y2))
    | _ => F
Proof
  Cases_on ‘x’ \\ Cases_on ‘y’ \\ fs []
  \\ fs [locationTheory.locnle_def] \\ EVAL_TAC \\ fs []
QED

val r = translate locnle;

Theorem INTRO_FLOOKUP:
   (if n ∈ FDOM G.rules then
      ispegexec$EV (G.rules ' n) i x r eo errs y z
    else Looped) =
   (case FLOOKUP G.rules n of
      NONE => Looped
    | SOME v => ispegexec$EV v i x r eo errs y z)
Proof
  SRW_TAC [] [finite_mapTheory.FLOOKUP_DEF]
QED

(* add_Dlet only accepts top-level vals whose code does not call functions
   (no_ptr_eq), so purePEG is not translated as a value: its rules are
   unfolded into a lookup function and the parser loop is specialised *)

Definition pure_peg_rules_def:
  pure_peg_rules n i x r eo errs y z =
    case FLOOKUP purePEG.rules n of
    | NONE => Looped
    | SOME v => ispegexec$EV v i x r eo errs y z
End

Theorem option_CASE_FLOOKUP_SIMP[local]:
  option_CASE (FLOOKUP FEMPTY n) f h = f ∧
  option_CASE (FLOOKUP (m |+ (a,b)) n) f h =
  if n = a then h b else option_CASE (FLOOKUP m n) f h
Proof
  rw [] >> gvs [finite_mapTheory.FLOOKUP_SIMP]
QED

val r = translate (pure_peg_rules_def
                   |> SRULE [purePEGTheory.purePEG_def, finite_mapTheory.FUPDATE_LIST,
                             FOLDL, option_CASE_FLOOKUP_SIMP]);

Definition pure_coreloop_def:
  pure_coreloop s = coreloop purePEG s
End

val purePEG_fields =
  map (SIMP_CONV (srw_ss()) [purePEGTheory.purePEG_def])
    [“purePEG.anyEOF”, “purePEG.tokFALSE”, “purePEG.tokEOF”,
     “purePEG.notFAIL”, “purePEG.iFAIL”] |> LIST_CONJ;

val r = translate (def_of_const ``coreloop`` |> ISPEC ``purePEG``
                   |> RW [INTRO_FLOOKUP] |> RW1 [FUN_EQ_THM]
                   |> RW [GSYM pure_peg_rules_def, GSYM pure_coreloop_def,
                          purePEG_fields]);

Definition pure_peg_exec_def:
  pure_peg_exec e i p r eo errs k fk = ispeg_exec purePEG e i p r eo errs k fk
End

val r = translate (pure_peg_exec_def
                   |> RW [ispegexecTheory.peg_exec_def, GSYM pure_coreloop_def]);

val r = translate (string_to_cst_def |> RW [GSYM pure_peg_exec_def]);

(*-----------------------------------------------------------------------*
   AST translations
 *-----------------------------------------------------------------------*)

Theorem monad_unitbind_assert:
  !b x. OPTION_IGNORE_BIND (OPTION_GUARD b) x = if b then x else NONE
Proof
  Cases THEN EVAL_TAC THEN SIMP_TAC std_ss []
QED

Theorem OPTION_BIND_THM:
   !x y. OPTION_BIND x y = case x of NONE => NONE | SOME i => y i
Proof
  Cases THEN SRW_TAC [] []
QED

Theorem THE_orelse:
  THE (x ++ SOME y) = case x of SOME z => z | NONE => y
Proof
  Cases_on ‘x’ \\ fs [optionTheory.OPTION_CHOICE_def]
QED

val _ = (extra_preprocessing :=
  [MEMBER_INTRO,MAP,OPTION_BIND_THM,monad_unitbind_assert,THE_orelse,
   cst_to_astTheory.grab_eq,
   cst_to_astTheory.grabPairs_eq,
   cst_to_astTheory.grabsepby_eq]);

val r = translate (def_of_const “cst_to_ast$grab'”);

val r = translate (def_of_const “cst_to_ast$grabsepby'”);

val r = translate (def_of_const “cst_to_ast$grabPairs'”);

val r = translate (def_of_const “cst_to_ast$mkSym”)

val r = translate (def_of_const “cst_to_ast$mkFunTy”);

val r = translate_no_ind (def_of_const “cst_to_ast$astType”);

Theorem asttype_ind[local]:
  asttype_ind (:'a)
Proof
  once_rewrite_tac [fetch "-" "asttype_ind_def"]
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ last_x_assum match_mp_tac
  \\ rpt strip_tac
  \\ full_simp_tac bool_ss [NOT_CONS_NIL,NOT_NIL_CONS,CONS_11,SOME_11]
  \\ gvs [PULL_EXISTS]
  \\ gvs [AllCaseEqs()]
QED

val _ = asttype_ind |> update_precondition;

val res = translate_no_ind cst_to_astTheory.optLAST_def;

Theorem optlast_ind[local]:
  optlast_ind (:α) (:γ) (:β)
Proof
  once_rewrite_tac [fetch "-" "optlast_ind_def"]
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ last_x_assum match_mp_tac
  \\ rpt strip_tac \\ fs []
  \\ gvs [FORALL_PROD, SF ETA_ss]
QED

val _ = optlast_ind |> update_precondition;

val r = translate precparserTheory.isFinal_def;
val r = translate (def_of_const “precparse1”);
val r = translate (def_of_const “precparse” |> DefnBase.one_line_ify NONE);

val precparse_side = Q.prove(`
  ∀x y. precparse_side x y ⇔ T`,
  simp [FORALL_PROD] >>
  ho_match_mp_tac precparserTheory.precparse_ind >> rw [] >>
  simp [Once (fetch "-" "precparse_side_def")] >>
  rw [] >>
  gvs [DefnBase.one_line_ify NONE precparserTheory.isFinal_def] >>
  every_case_tac \\ fs [fetch "-" "outr_side_def"])
  |> update_precondition;

val r = translate (def_of_const “cst_to_ast$tok_action”);

val r = translate cst_to_astTheory.handlePrecs_def;

Theorem OPT_MMAP_eq[local]:
  ∀xs f. OPT_MMAP f xs = OPT_MMAP I (MAP f xs)
Proof
  Induct \\ fs [OPT_MMAP_def]
QED

val r = translate (cst_to_astTheory.exp_to_pat_def |> RW1 [OPT_MMAP_eq]);

(*
val r = translate (def_of_const “grab”);
val r = translate (def_of_const “grabPairs”);
val r = translate (def_of_const “grabsepby”);
*)

val r = translate (def_of_const “strip_comb”);

val r = translate_no_ind
  (def_of_const “cst_to_ast$astExp”
   |> ONCE_REWRITE_RULE [OPT_MMAP_eq]);

Theorem astexp_ind[local]:
  astexp_ind (:'a)
Proof
  once_rewrite_tac [fetch "-" "astexp_ind_def"]
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ match_mp_tac cst_to_astTheory.astExp_ind
  \\ rpt strip_tac
  \\ last_x_assum match_mp_tac
  \\ rpt strip_tac
  \\ rpt var_eq_tac
  \\ fs []
  \\ gvs [] \\ every_case_tac \\ fs []
  \\ gvs [AllCaseEqs(),SF DNF_ss,LLOOKUP_def]
  \\ gvs [cst_to_astTheory.grab_eq,EVAL “LLOOKUP [x;y] 1”]
QED

val _ = astexp_ind |> update_precondition;

val r = translate (def_of_const “cst_to_ast$astValBinding”);
val r = translate (def_of_const “cst_to_ast$astDecl”);
val r = translate (def_of_const “cst_to_ast$astDecls”);

val r = translate_no_ind
  (def_of_const “ast_to_cexp$translate_type”
   |> ONCE_REWRITE_RULE [OPT_MMAP_eq]);

Theorem translate_type_ind[local]:
  translate_type_ind
Proof
  once_rewrite_tac [fetch "-" "translate_type_ind_def"]
  \\ rpt gen_tac
  \\ rpt (disch_then strip_assume_tac)
  \\ match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ last_x_assum match_mp_tac
  \\ rw [] \\ gvs []
QED

val _ = translate_type_ind |> update_precondition;

Theorem translate_type_side[local]:
  ∀x y z. translate_type_side x y z
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt gen_tac \\ rpt conj_tac \\ rpt gen_tac \\ TRY strip_tac
  \\ once_rewrite_tac [fetch "-" "translate_type_side_def"]
  \\ rpt strip_tac \\ gvs []
QED

val _ = translate_type_side |> update_precondition;

Theorem FRONT_alt_def[local]:
  FRONT (h::t) = if NULL t then [] else h::FRONT t
Proof
  rw[FRONT_DEF] >> gvs[] >> Cases_on `t` >> gvs[]
QED

val r = translate FRONT_alt_def;

val front_1_side = Q.prove (
  `∀v. front_1_side v ⇔ ¬NULL v`,
  simp[Once $ fetch "-" "front_1_side_def"] >>
  Induct >> rw[] >> gvs[] >> simp[Once $ fetch "-" "front_1_side_def"])
  |> update_precondition;

val r = translate_no_ind (def_of_const “ast_to_cexp$translate_exp”);

val r = translate (def_of_const “ast_to_cexp$translate_decs”);
val r = translate (def_of_const “ast_to_cexp$decls_to_letrec”);

(* ------------------------------------------------------------------- *)

val r = translate string_to_asts_def;
val r = translate (pure_varsTheory.empty_def |> CONV_RULE (RHS_CONV EVAL));
val _ = use_mem_intro := true; (* MEM is x IN set l in HOL master *)
val r = translate ast_to_cexpTheory.cexp_wf_alt_def; (* TODO bad induction *)
val _ = use_mem_intro := false;
val r = translate pure_cexpTheory.NestedCase_free_def; (* TODO bad induction *)
val r = translate string_to_cexp_def;
