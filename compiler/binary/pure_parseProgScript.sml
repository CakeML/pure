(*
  Translation of PureLang parser
 *)
Theory pure_parseProg
Ancestors
  pure_typing pure_backendProg pureParse
Libs
  basis

val _ = translation_extends "pure_backendProg";

(* option functions with function arguments: the preconditions of the
   function arguments are only needed where they are applied *)

val r = cml_trans_ho_pre "option_bind_pre" OPTION_BIND_def;

Theorem option_bind_pre_thm[local]:
  option_bind_pre f_pre x f ⇔ ∀y. x = SOME y ⇒ f_pre y
Proof
  Cases_on ‘x’ \\ simp [fetch "-" "option_bind_pre_def"]
QED

val _ = update_precondition option_bind_pre_thm;

val r = cml_trans_ho_pre "option_all_pre" OPTION_ALL_def;

Theorem option_all_pre_thm[local]:
  option_all_pre P_pre P x ⇔ ∀y. x = SOME y ⇒ P_pre y
Proof
  Cases_on ‘x’ \\ simp [fetch "-" "option_all_pre_def"]
QED

val _ = update_precondition option_all_pre_thm;

val r = cml_trans_ho_pre "opt_mmap_pre" OPT_MMAP_def;

Theorem opt_mmap_pre_thm[local]:
  opt_mmap_pre f_pre f xs ⇔ ∀x. MEM x xs ⇒ f_pre x
Proof
  Induct_on ‘xs’ \\ simp [Once (fetch "-" "opt_mmap_pre_def")]
  \\ simp [DISJ_IMP_THM, FORALL_AND_THM, CONJ_COMM]
QED

val _ = update_precondition opt_mmap_pre_thm;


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

val r = cml_auto_trans_pre "num_from_dec_string_alt_pre" pure_lexer_implTheory.num_from_dec_string_alt_def;
val r = cml_trans_pre "num_from_hex_string_alt_pre" pure_lexer_implTheory.num_from_hex_string_alt_def;

Theorem l2n_pre:
  ∀b a. a ≠ 0 ⇒ l2n_pre a b
Proof
  Induct>>
  rw[Once (fetch"-""l2n_pre_def")]
QED

val _ = update_precondition l2n_pre;

val num_from_dec_string_alt_pre = Q.prove(`
  ∀x. num_from_dec_string_alt_pre x ⇔ T`,
  simp[Once (fetch"-""num_from_dec_string_alt_pre_def")]>>
  strip_tac>>CONJ_TAC
  >-
    simp[Once (fetch"-""s2n_pre_def"),l2n_pre]
  >>
    simp[Once (fetch"-""unhex_alt_pre_def"),Once (fetch"-""unhex_pre_def"),
         isDigit_def,isHexDigit_def]>>Cases>>
    fs[ORD_CHR]>>
    strip_tac>>
    fs[]) |> update_precondition;

val num_from_hex_string_alt_pre = Q.prove(`
  ∀x. num_from_hex_string_alt_pre x ⇔ T`,
  simp[Once (fetch"-""num_from_hex_string_alt_pre_def")]>>
  strip_tac>>CONJ_TAC
  >-
    simp[Once (fetch"-""s2n_pre_def"),l2n_pre]
  >>
    simp[Once (fetch"-""unhex_alt_pre_def"),Once (fetch"-""unhex_pre_def"),
         isDigit_def,isHexDigit_def]>>Cases>>
    fs[ORD_CHR]>>
    strip_tac>>
    fs[]) |> update_precondition;

val r = cml_auto_trans pure_lexer_implTheory.read_string_def;

val r = cml_trans_pre "el_pre" EL;

val el_pre = Q.prove(`
  ∀x l.
  el_pre x l ⇔ x < LENGTH l`,
  Induct_on ‘x’ \\ Cases_on ‘l’ \\ simp [Once (fetch"-""el_pre_def")])
  |> update_precondition;

Theorem and_to_if[local]:
  (xs ≠ [] ∧ c ⇔ if xs = [] then F else c) ∧
  ((b ⇒ c) ⇔ if b then c else T)
Proof
  Cases_on ‘xs = []’ \\ fs []
  \\ Cases_on ‘b’ \\ fs []
QED

val r = cml_auto_trans_pre "next_sym_alt_pre" (pure_lexer_implTheory.next_sym_alt_def |> RW [and_to_if]);

Theorem read_while_thm'[local]:
  ∀cs s cs' s'. read_while P cs s = (s', cs') ⇒ STRLEN s' ≥ STRLEN s
Proof
  Induct >> rw[] >>
  gvs[pure_lexer_implTheory.read_while_def, IMPLODE_EXPLODE_I] >>
  gvs[AllCaseEqs()] >> last_x_assum drule >> simp[]
QED

val next_sym_alt_pre = Q.prove(`
  ∀x l. next_sym_alt_pre x l ⇔ T`,
  ho_match_mp_tac pure_lexer_implTheory.next_sym_alt_ind>>rw[]>>
  simp[Once (fetch"-""next_sym_alt_pre_def"),num_from_dec_string_alt_pre,
       num_from_hex_string_alt_pre] >>
  rw[] >> gvs[pure_lexer_implTheory.read_while_def] >>
  imp_res_tac read_while_thm' >> gvs[]) |> update_precondition;

val r = cml_auto_trans pure_lexer_implTheory.lexer_fun_def;

val _ = (length (hyp r) = 0) orelse fail (); (* no preconditions *)

(*-----------------------------------------------------------------------*
   PEG parser (string_to_cst)
 *-----------------------------------------------------------------------*)

val _ = register_type “:expAST”;

val r = cml_trans listTheory.LIST_REL_def;
val r = cml_trans purePEGTheory.mktoklf_def;

val r = cml_trans_pre "validaddsym_pre" (def_of_const ``validAddSym``);

Theorem validaddsym_pre_lemma[local]:
  ∀x. validaddsym_pre x = T
Proof
  simp[fetch "-" "validaddsym_pre_def"]
QED

val _ = update_precondition validaddsym_pre_lemma;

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

val r = cml_trans locnle;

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

val r = cml_auto_trans (pure_peg_rules_def
                   |> SRULE [purePEGTheory.purePEG_def, finite_mapTheory.FUPDATE_LIST,
                             FOLDL, option_CASE_FLOOKUP_SIMP]);

Definition pure_coreloop_def:
  pure_coreloop s = coreloop purePEG s
End

val purePEG_fields =
  map (SIMP_CONV (srw_ss()) [purePEGTheory.purePEG_def])
    [“purePEG.anyEOF”, “purePEG.tokFALSE”, “purePEG.tokEOF”,
     “purePEG.notFAIL”, “purePEG.iFAIL”] |> LIST_CONJ;

val r = cml_auto_trans_pre "pure_coreloop_pre" (def_of_const ``coreloop`` |> ISPEC ``purePEG``
                   |> RW [INTRO_FLOOKUP] |> RW1 [FUN_EQ_THM]
                   |> RW [GSYM pure_peg_rules_def, GSYM pure_coreloop_def,
                          purePEG_fields]);

Definition pure_peg_exec_def:
  pure_peg_exec e i p r eo errs k fk = ispeg_exec purePEG e i p r eo errs k fk
End

val r = cml_trans_pre "pure_peg_exec_pre" (pure_peg_exec_def
                   |> RW [ispegexecTheory.peg_exec_def, GSYM pure_coreloop_def]);

val r = cml_trans_pre "string_to_cst_pre" (string_to_cst_def |> RW [GSYM pure_peg_exec_def]);

Theorem string_to_cst_pre[local]:
  ∀s. string_to_cst_pre s
Proof
  rw [fetch "-" "string_to_cst_pre_def", fetch "-" "pure_peg_exec_pre_def",
      fetch "-" "pure_coreloop_pre_def"]
  \\ qspec_then ‘lexer_fun s’ strip_assume_tac purePEGTheory.owhile_nDecls_total
  \\ fs [INTRO_FLOOKUP, GSYM pure_peg_rules_def, purePEG_fields,
         purePEGTheory.NT_def]
  \\ pop_assum mp_tac \\ CONV_TAC (DEPTH_CONV ETA_CONV) \\ fs []
QED

val _ = update_precondition string_to_cst_pre;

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

val r = cml_auto_trans (def_of_const “cst_to_ast$grab'”);

val r = cml_auto_trans (def_of_const “cst_to_ast$grabsepby'”);

val r = cml_trans (def_of_const “cst_to_ast$grabPairs'”);

val r = cml_trans (def_of_const “cst_to_ast$mkSym”)

val r = cml_trans (def_of_const “cst_to_ast$mkFunTy”);

val r = cml_trans_pre "asttype_pre astseptype_pre asttypebasel_pre" (def_of_const “cst_to_ast$astType”);

Theorem asttype_pre[local]:
  (∀nt (pt:(tokens$token, ppegnt, 'a) parsetree). asttype_pre nt pt) ∧
  (∀sept nt (pts:(tokens$token, ppegnt, 'a) parsetree list).
     astseptype_pre sept nt pts) ∧
  (∀(pts:(tokens$token, ppegnt, 'a) parsetree list). asttypebasel_pre pts)
Proof
  ho_match_mp_tac cst_to_astTheory.astType_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "asttype_pre_def"]
  \\ gvs [AllCaseEqs()]
  \\ rw [] \\ gvs [SF SFY_ss]
QED

val _ = asttype_pre |> update_precondition;

val res = cml_trans_pre "optlast_pre" cst_to_astTheory.optLAST_def;

Theorem optlast_pre[local]:
  ∀k f xs. optlast_pre k f xs
Proof
  ho_match_mp_tac cst_to_astTheory.optLAST_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "optlast_pre_def"]
  \\ gvs [SF ETA_ss]
QED

val _ = optlast_pre |> update_precondition;

val r = cml_trans precparserTheory.isFinal_def;
val r = cml_trans (def_of_const “precparse1”);
val r = cml_auto_trans_pre "precparse_pre" (def_of_const “precparse” |> DefnBase.one_line_ify NONE);

val precparse_pre = Q.prove(`
  ∀x y. precparse_pre x y ⇔ T`,
  simp [FORALL_PROD] >>
  ho_match_mp_tac precparserTheory.precparse_ind >> rw [] >>
  simp [Once (fetch "-" "precparse_pre_def")] >>
  rw [] >>
  gvs [DefnBase.one_line_ify NONE precparserTheory.isFinal_def] >>
  every_case_tac \\ fs [fetch "-" "outr_pre_def"])
  |> update_precondition;

val r = cml_auto_trans (def_of_const “cst_to_ast$tok_action”);

val r = cml_auto_trans cst_to_astTheory.handlePrecs_def;

Theorem OPT_MMAP_eq[local]:
  ∀xs f. OPT_MMAP f xs = OPT_MMAP I (MAP f xs)
Proof
  Induct \\ fs [OPT_MMAP_def]
QED

val r = cml_trans (cst_to_astTheory.exp_to_pat_def |> RW1 [OPT_MMAP_eq]);

(*
val r = cml_trans (def_of_const “grab”);
val r = cml_trans (def_of_const “grabPairs”);
val r = cml_trans (def_of_const “grabsepby”);
*)

val r = cml_trans (def_of_const “strip_comb”);

val _ = cml_auto_trans_pre "astexp_pre astsepexp_pre astexpdec_pre astdostmt_pre astdoblock_pre astpatalts_pre astpatalt_pre"
  (def_of_const “cst_to_ast$astExp”
   |> ONCE_REWRITE_RULE [OPT_MMAP_eq]);

Theorem OPTION_GUARD_IGNORE_BIND[local]:
  do assert b; x od = if b then x else NONE
Proof
  Cases_on ‘b’ \\ simp []
QED

Theorem astexp_pre[local]:
  (∀nt (pt:(tokens$token, ppegnt, 'a) parsetree). astexp_pre nt pt) ∧
  (∀t (pts:(tokens$token, ppegnt, 'a) parsetree list). astsepexp_pre t pts) ∧
  (∀(pt:(tokens$token, ppegnt, 'a) parsetree). astexpdec_pre pt) ∧
  (∀(pt:(tokens$token, ppegnt, 'a) parsetree). astdostmt_pre pt) ∧
  (∀(pt:(tokens$token, ppegnt, 'a) parsetree). astdoblock_pre pt) ∧
  (∀(pt:(tokens$token, ppegnt, 'a) parsetree). astpatalts_pre pt) ∧
  (∀(pt:(tokens$token, ppegnt, 'a) parsetree). astpatalt_pre pt)
Proof
  ho_match_mp_tac cst_to_astTheory.astExp_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "astexp_pre_def"]
  \\ gvs [AllCaseEqs(), OPTION_GUARD_IGNORE_BIND]
  \\ rw [] \\ gvs [SF SFY_ss]
  \\ gvs [cst_to_astTheory.grab_eq]
QED

val _ = astexp_pre |> update_precondition;

val r = cml_auto_trans (def_of_const “cst_to_ast$astValBinding”);
val r = cml_auto_trans (def_of_const “cst_to_ast$astDecl”);
val r = cml_trans (def_of_const “cst_to_ast$astDecls”);

val r = cml_trans_pre "translate_type_pre"
  (def_of_const “ast_to_cexp$translate_type”
   |> ONCE_REWRITE_RULE [OPT_MMAP_eq]);

Theorem translate_type_pre[local]:
  ∀x y z. translate_type_pre x y z
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt gen_tac \\ rpt conj_tac \\ rpt gen_tac \\ TRY strip_tac
  \\ once_rewrite_tac [fetch "-" "translate_type_pre_def"]
  \\ rpt strip_tac \\ gvs []
QED

val _ = translate_type_pre |> update_precondition;

Theorem FRONT_alt_def[local]:
  FRONT (h::t) = if NULL t then [] else h::FRONT t
Proof
  rw[FRONT_DEF] >> gvs[] >> Cases_on `t` >> gvs[]
QED

val r = cml_trans_pre "front_pre" FRONT_alt_def;

val front_pre = Q.prove (
  `∀v. front_pre v ⇔ ¬NULL v`,
  simp[Once $ fetch "-" "front_pre_def"] >>
  Induct >> rw[] >> gvs[] >> simp[Once $ fetch "-" "front_pre_def"])
  |> update_precondition;

val r = cml_auto_trans_pre "translate_exp_pre translate_edecs_pre" (def_of_const “ast_to_cexp$translate_exp”);

Theorem translate_exp_pre[local]:
  (∀(t:('a, 'b # (mlstring # 'c list) list) map) e. translate_exp_pre t e) ∧
  (∀(t:('a, 'b # (mlstring # 'c list) list) map) ds. translate_edecs_pre t ds)
Proof
  ho_match_mp_tac ast_to_cexpTheory.translate_exp_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "translate_exp_pre_def"]
  \\ rw [] \\ gvs [SF SFY_ss, NULL_EQ]
  (* the IH states the OPT_MMAP with the original do-notation function *)
  \\ qpat_x_assum ‘∀pes. OPT_MMAP _ _ = _ ⇒ _’ irule
  \\ qmatch_goalsub_abbrev_tac ‘OPT_MMAP f1 _ = _’
  \\ qmatch_asmsub_abbrev_tac ‘OPT_MMAP f2 _ = _’
  \\ ‘f1 = f2’ by
    (simp [Abbr ‘f1’, Abbr ‘f2’, FUN_EQ_THM, FORALL_PROD]
     \\ rpt gen_tac \\ rpt CASE_TAC \\ simp [])
  \\ gvs []
QED

val _ = translate_exp_pre |> update_precondition;

val r = cml_trans_pre "translate_decs_pre" (def_of_const “ast_to_cexp$translate_decs”);

Theorem translate_decs_pre[local]:
  ∀t ds. translate_decs_pre t ds
Proof
  gen_tac \\ Induct
  \\ once_rewrite_tac [fetch "-" "translate_decs_pre_def"] \\ simp []
QED

val _ = translate_decs_pre |> update_precondition;

val r = cml_auto_trans (def_of_const “ast_to_cexp$decls_to_letrec”);

(* ------------------------------------------------------------------- *)

val r = cml_trans string_to_asts_def;
val r = cml_auto_trans (pure_varsTheory.empty_def |> CONV_RULE (RHS_CONV EVAL));
(* translated here, before use_mem_intro is set, where its induction is
   proved automatically *)
val r = cml_trans pure_cexpTheory.cepat_vars_l_def;
val _ = use_mem_intro := true; (* MEM is x IN set l in HOL master *)
val r = cml_auto_trans_pre "cexp_wf_pre" ast_to_cexpTheory.cexp_wf_alt_def;

Theorem cexp_wf_pre[local]:
  ∀e. cexp_wf_pre e
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "cexp_wf_pre_def"]
  \\ gvs [] \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = cexp_wf_pre |> update_precondition;
val _ = use_mem_intro := false;
val r = cml_trans_pre "nestedcase_free_pre"
          (pure_cexpTheory.NestedCase_free_def |> REWRITE_RULE [combinTheory.o_DEF]);

Theorem nestedcase_free_pre[local]:
  ∀e. nestedcase_free_pre e
Proof
  ho_match_mp_tac pure_cexpTheory.NestedCase_free_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "nestedcase_free_pre_def"]
  \\ gvs [] \\ rw [] \\ gvs [SF SFY_ss, combinTheory.o_DEF]
QED

val _ = nestedcase_free_pre |> update_precondition;
val r = cml_auto_trans string_to_cexp_def;
