(*
  Translation of PureCake compiler's front end
 *)
Theory pure_frontendProg
Ancestors
  pure_dead_let pure_letrec_spec_cexp pure_compiler
  pure_inferProg pure_letrec_cexp pure_demands_analysis
  pure_freshen pure_inline_cexp pure_print topological_sort
Libs
  basis

val _ = translation_extends "pure_inferProg";


(* MEM is x IN set l in HOL master; translate it as MEMBER *)
val _ = use_mem_intro := true;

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

val _ = (extra_preprocessing := [MEMBER_INTRO,MAP]);

(*-----------------------------------------------------------------------*
   str_of
 *-----------------------------------------------------------------------*)

val r = cml_trans source_valuesTheory.list_def;
val r = cml_trans_pre "sexp_of_op_pre" pure_printTheory.sexp_of_op_def;

Theorem sexp_of_op_pre[local]:
  ∀p. sexp_of_op_pre p
Proof
  rw [fetch "-" "sexp_of_op_pre_def"] \\ intLib.COOPER_TAC
QED

val _ = sexp_of_op_pre |> update_precondition;

val r = cml_trans_pre "sexp_of_cepat_pre" pure_printTheory.sexp_of_cepat_def;

Theorem sexp_of_cepat_pre[local]:
  ∀p. sexp_of_cepat_pre p
Proof
  ho_match_mp_tac pure_cexpTheory.cepat_ind_alt
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "sexp_of_cepat_pre_def"]
  \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = sexp_of_cepat_pre |> update_precondition;

val r = cml_trans_pre "sexp_of_pre" (pure_printTheory.sexp_of_def |> DefnBase.one_line_ify NONE)

Theorem sexp_of_pre[local]:
  ∀e. sexp_of_pre e
Proof
  ho_match_mp_tac pure_printTheory.sexp_of_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "sexp_of_pre_def"]
  \\ gvs [SF SFY_ss, FORALL_PROD]
QED

val _ = sexp_of_pre |> update_precondition;

val r = cml_trans printingTheory.vs2str_def;
val r = cml_trans pure_printTheory.str_of_def;

(*-----------------------------------------------------------------------*
   transform_cexp
 *-----------------------------------------------------------------------*)

val r = cml_trans_pre "init_sets_pre" init_sets_def;

Theorem init_sets_pre[local]:
  ∀e. init_sets_pre e
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "init_sets_pre_def"]
  \\ gvs [] \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = init_sets_pre |> update_precondition;
val r = cml_trans_pre "letrec_recurse_cexp_pre" letrec_recurse_cexp_def;

Theorem letrec_recurse_cexp_pre[local]:
  ∀f e. letrec_recurse_cexp_pre f e
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "letrec_recurse_cexp_pre_def"]
  \\ gvs [] \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = letrec_recurse_cexp_pre |> update_precondition;
val r = cml_trans make_distinct_def;
val r = cml_trans distinct_cexp_def;
val r = cml_auto_trans_pre "letrec_recurse_fvs_pre" letrec_recurse_fvs_def;

Theorem letrec_recurse_fvs_pre[local]:
  ∀f e. letrec_recurse_fvs_pre f e
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "letrec_recurse_fvs_pre_def"]
  \\ gvs [] \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = letrec_recurse_fvs_pre |> update_precondition;
val r = cml_auto_trans subspt_eq;
Theorem top_sort_aux_sets[local]:
  ∀ns reach acc. ∃res.
    top_sort_aux ns reach acc = res ++ acc ∧
    set (FLAT res) = set ns
Proof
  recInduct top_sort_aux_ind >> rw[top_sort_aux_def] >>
  qpat_abbrev_tac `parts = partition _ _ _ _` >>
  PairCases_on `parts` >> gvs[] >>
  drule partition_thm >> strip_tac >> gvs[] >>
  gvs[EXTENSION] >> metis_tac[]
QED

Theorem top_sort_sets[local]:
  ∀l. set (FLAT (top_sort l)) = set (MAP FST l)
Proof
  rw[top_sort_def] >>
  qmatch_goalsub_abbrev_tac `top_sort_aux ns reach acc` >>
  qspecl_then [`ns`,`reach`,`acc`] assume_tac top_sort_aux_sets >>
  unabbrev_all_tac >> gvs[]
QED

(* copied from pure_letrec_cexpProofTheory, which binary does not build on *)
Theorem top_sort_any_sets[local]:
  ∀l. set (FLAT (top_sort_any l)) = set (MAP FST l)
Proof
  gen_tac >> once_rewrite_tac[top_sort_any_def] >> LET_ELIM_TAC >>
  IF_CASES_TAC >- gvs[NULL_EQ] >>
  simp[GSYM MAP_FLAT, LIST_TO_SET_MAP, Abbr `nesting`] >>
  simp[top_sort_sets, combinTheory.o_DEF, LAMBDA_PROD] >>
  rw[EXTENSION, indexedListsTheory.MEM_MAPi, PULL_EXISTS, UNCURRY] >>
  simp[Abbr `from_num`, lookup_fromAList] >>
  `∀l k. ALOOKUP (MAPi (λi n. (i,n)) l) k =
      if k < LENGTH l then SOME (EL k l) else NONE` by (
      Induct using SNOC_INDUCT >> gvs[SNOC_APPEND] >>
      gvs[ALOOKUP_APPEND, EL_APPEND_EQN, indexedListsTheory.MAPi_APPEND] >> rw[]) >>
  rw[Abbr `names`] >> csimp[EL_MAP] >>
  simp[MEM_MAP, MEM_EL, PULL_EXISTS]
QED

val r = cml_auto_trans_pre "top_sort_any_pre" top_sort_any_def;

Theorem top_sort_any_pre[local]:
  ∀l. top_sort_any_pre l
Proof
  rw [fetch "-" "top_sort_any_pre_def"] \\ gvs [NULL_EQ]
QED

val _ = top_sort_any_pre |> update_precondition;

val r = cml_trans_pre "split_one_cexp_pre" split_one_cexp_def;

Theorem split_one_cexp_pre[local]:
  ∀fns. split_one_cexp_pre fns
Proof
  rw [fetch "-" "split_one_cexp_pre_def"]
  \\ qmatch_asmsub_abbrev_tac ‘top_sort_any deps’
  \\ ‘MEM x' (FLAT (top_sort_any deps))’ by (simp [MEM_FLAT] \\ metis_tac [])
  \\ qspec_then ‘deps’ mp_tac top_sort_any_sets
  \\ rewrite_tac [EXTENSION] \\ disch_then (qspec_then ‘x'’ mp_tac)
  \\ simp [Abbr ‘deps’, MEM_MAP, PULL_EXISTS, FORALL_PROD]
  \\ rw [] \\ Cases_on ‘ALOOKUP fns x'’
  \\ gvs [ALOOKUP_NONE, MEM_MAP, EXISTS_PROD, SF SFY_ss]
QED

val _ = split_one_cexp_pre |> update_precondition;

val r = cml_auto_trans split_all_cexp_def;
val r = cml_auto_trans clean_all_cexp_def;
val r = cml_trans clean_cexp_def;
val r = cml_auto_trans transform_cexp_def;

(*-----------------------------------------------------------------------*
   demands_analysis
 *-----------------------------------------------------------------------*)

val r = cml_trans_pre "compute_freevars_pre" pure_demands_analysisTheory.compute_freevars_def;

Theorem compute_freevars_pre[local]:
  ∀e. compute_freevars_pre e
Proof
  ho_match_mp_tac pure_demands_analysisTheory.compute_freevars_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "compute_freevars_pre_def"]
  \\ gvs [] \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = compute_freevars_pre |> update_precondition;
val r = cml_auto_trans_pre "fixpoint1_pre" pure_demands_analysisTheory.fixpoint1_def;

Theorem fixpoint1_pre[local]:
  ∀c e fds. fixpoint1_pre c e fds
Proof
  ho_match_mp_tac pure_demands_analysisTheory.fixpoint1_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "fixpoint1_pre_def"]
  \\ gvs [] \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = fixpoint1_pre |> update_precondition;
val r = cml_auto_trans_pre "compute_fixpoint_rec_pre"
          pure_demands_analysisTheory.compute_fixpoint_rec_def;

Theorem compute_fixpoint_rec_pre[local]:
  ∀n xs. compute_fixpoint_rec_pre n xs
Proof
  Induct
  \\ once_rewrite_tac [fetch "-" "compute_fixpoint_rec_pre_def"]
  \\ gvs [] \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = compute_fixpoint_rec_pre |> update_precondition;
val r = cml_auto_trans_pre "demands_analysis_fun_pre" demands_analysis_fun_def;

Theorem demands_analysis_fun_pre[local]:
  ∀c e fds. demands_analysis_fun_pre c e fds
Proof
  ho_match_mp_tac demands_analysis_fun_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "demands_analysis_fun_pre_def"]
  \\ gvs [ml_translatorTheory.pair_CASE_UNCURRY, SF ETA_ss]
  \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
  \\ qmatch_goalsub_abbrev_tac ‘FOLDL f1 _ _’
  \\ qmatch_asmsub_abbrev_tac ‘FOLDL f2 _ _’
  \\ ‘f1 = f2’ by simp [Abbr ‘f1’, Abbr ‘f2’, FUN_EQ_THM, FORALL_PROD]
  \\ gvs []
QED

val _ = demands_analysis_fun_pre |> update_precondition;
val r = cml_trans demands_analysis_def;

(*-----------------------------------------------------------------------*
   freshening
 *-----------------------------------------------------------------------*)

val r = cml_trans freshen_return_def;
val r = cml_trans freshen_bind_def;
val r = cml_trans freshen_ignore_bind_def;
val r = cml_trans_ho_pre "freshen_mapM_pre" freshen_mapM_def;

Theorem freshen_mapM_pre_thm[local]:
  freshen_mapM_pre f_pre f xs ⇔ ∀x s. MEM x xs ⇒ f_pre x s
Proof
  Induct_on ‘xs’ \\ simp [Once (fetch "-" "freshen_mapM_pre_def")]
  \\ metis_tac []
QED

val _ = update_precondition freshen_mapM_pre_thm;
val r = cml_trans fresh_boundvar_def;
val r = cml_trans fresh_boundvars_def;
val r = cml_trans_pre "freshen_aux_pre freshen_aux_list_pre" freshen_aux_def;

Theorem freshen_aux_pre[local]:
  (∀m (e:'a pure_cexp$cexp). freshen_aux_pre m e) ∧
  (∀m (es:'a pure_cexp$cexp list). freshen_aux_list_pre m es)
Proof
  ho_match_mp_tac freshen_aux_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "freshen_aux_pre_def"]
  \\ gvs [ml_translatorTheory.pair_CASE_UNCURRY, SF ETA_ss]
  \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = freshen_aux_pre |> update_precondition;
val r = cml_trans freshen_cexp_def;

(*-----------------------------------------------------------------------*
   inlining TODO various unproved preconditions
 *-----------------------------------------------------------------------*)

val r = cml_trans_pre "dead_let_pre" dead_let_def;

Theorem dead_let_pre[local]:
  ∀e. dead_let_pre e
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "dead_let_pre_def"]
  \\ gvs [ml_translatorTheory.pair_CASE_UNCURRY, SF ETA_ss]
  \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = dead_let_pre |> update_precondition;
val r = cml_auto_trans_pre "boundvars_of_pre" boundvars_of_def;

Theorem boundvars_of_pre[local]:
  ∀e. boundvars_of_pre e
Proof
  ho_match_mp_tac (latest_ind ())
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "boundvars_of_pre_def"]
  \\ gvs [ml_translatorTheory.pair_CASE_UNCURRY, SF ETA_ss]
  \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = boundvars_of_pre |> update_precondition;

val r = cml_auto_trans min_call_args_def;
val r = cml_trans const_call_args_def;
val r = cml_trans all_somes_def;
val r = cml_trans split_at_def;
val r = cml_trans drop_common_prefix_def;
val r = cml_trans drop_common_suffix_def;
val r = cml_trans delete_with_def;
val r = cml_auto_trans spec_one_def;
val r = cml_trans specialise_each_def;
val r = cml_trans specialise_def;
val r = cml_trans cheap_def;
val r = cml_auto_trans App_Lam_to_Lets_def;

val r = cml_auto_trans_pre "inline_pre inline_list_pre" inline_def;

Theorem inline_pre[local]:
  (∀m ns cl h (e:'a pure_cexp$cexp). inline_pre m ns cl h e) ∧
  (∀m ns cl h (es:'a pure_cexp$cexp list). inline_list_pre m ns cl h es)
Proof
  ho_match_mp_tac inline_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "inline_pre_def"]
  \\ gvs [ml_translatorTheory.pair_CASE_UNCURRY, SF ETA_ss]
  \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
QED

val _ = inline_pre |> update_precondition;
val r = cml_trans inline_all_def;
(* n - 1 here is meant to be truncated subtraction *)
val _ = use_sub_check true;
val r = cml_trans_pre "tree_size_heuristic_rec_pre" tree_size_heuristic_rec_def;
val _ = use_sub_check false;

Theorem tree_size_heuristic_rec_pre[local]:
  ∀n e. tree_size_heuristic_rec_pre n e
Proof
  ho_match_mp_tac tree_size_heuristic_rec_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "tree_size_heuristic_rec_pre_def"]
  \\ gvs [ml_translatorTheory.pair_CASE_UNCURRY, SF ETA_ss]
  \\ rw [] \\ gvs [GSYM MEMBER_INTRO, SF SFY_ss]
  \\ first_x_assum irule
  \\ ‘MEM x (e::es)’ by (asm_rewrite_tac [] \\ simp [])
  \\ fs []
QED

val _ = tree_size_heuristic_rec_pre |> update_precondition;
val r = cml_trans tree_size_heuristic_def;
val r = cml_trans inline_top_level_def;

(*-----------------------------------------------------------------------*
   ast_to_string
 *-----------------------------------------------------------------------*)

val r = cml_trans_pre "n2l_pre" numposrepTheory.n2l_def;

Theorem n2l_pre_thm[local]:
  ∀b n. n2l_pre b n ⇔ b ≠ 0
Proof
  ho_match_mp_tac numposrepTheory.n2l_ind \\ rw []
  \\ simp [Once (fetch "-" "n2l_pre_def")] \\ rw [] \\ gvs []
QED

val _ = update_precondition n2l_pre_thm;
val r = cml_trans_pre "hex_pre" ASCIInumbersTheory.HEX_def;

Theorem hex_pre_lt[local]:
  ∀n. n < 16 ⇒ hex_pre n
Proof
  rpt (CONV_TAC (numLib.BOUNDED_FORALL_CONV
                   (SIMP_CONV bool_ss [fetch "-" "hex_pre_def"]))
       \\ rewrite_tac [])
QED
val r = cml_trans_ho_pre "n2s_pre" ASCIInumbersTheory.n2s_def;

Theorem n2s_pre_thm[local]:
  n2s_pre f_pre b f n ⇔ b ≠ 0 ∧ ∀x. MEM x (n2l b n) ⇒ f_pre x
Proof
  simp [fetch "-" "n2s_pre_def"]
QED

val _ = update_precondition n2s_pre_thm;
val r = cml_trans_pre "num_to_dec_string_pre" num_to_dec_string_def;

Theorem num_to_dec_string_pre[local]:
  num_to_dec_string_pre n
Proof
  rw [fetch "-" "num_to_dec_string_pre_def"]
  \\ irule hex_pre_lt
  \\ qspecl_then [‘10’,‘n’] mp_tac numposrepTheory.n2l_BOUND
  \\ rw [EVERY_MEM] \\ res_tac \\ fs []
QED

val _ = update_precondition num_to_dec_string_pre;

val r = cml_trans_pre "num_to_hex_string_pre" num_to_hex_string_def;

Theorem num_to_hex_string_pre[local]:
  num_to_hex_string_pre n
Proof
  rw [fetch "-" "num_to_hex_string_pre_def"]
  \\ irule hex_pre_lt
  \\ qspecl_then [‘16’,‘n’] mp_tac numposrepTheory.n2l_BOUND
  \\ rw [EVERY_MEM] \\ res_tac \\ fs []
QED

val _ = update_precondition num_to_hex_string_pre;

val r = cml_trans ast_to_string_def;
