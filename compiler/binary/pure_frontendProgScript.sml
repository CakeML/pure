(*
  Translation of PureCake compiler's front end
 *)
Theory pure_frontendProg
Ancestors
  pure_dead_let pure_letrec_spec_cexp pure_compiler
  pure_inferProg pure_letrec_cexp pure_demands_analysis
  pure_freshen pure_inline_cexp pure_print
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
val r = cml_trans_pre "sexp_of_pre" (pure_printTheory.sexp_of_def |> DefnBase.one_line_ify NONE)
val r = cml_trans printingTheory.vs2str_def;
val r = cml_trans_pre "str_of_pre" pure_printTheory.str_of_def;

(*-----------------------------------------------------------------------*
   transform_cexp
 *-----------------------------------------------------------------------*)

val r = cml_trans_pre "init_sets_pre" init_sets_def;
val r = cml_trans_pre "letrec_recurse_cexp_pre" letrec_recurse_cexp_def;
val r = cml_trans make_distinct_def;
val r = cml_trans_pre "distinct_cexp_pre" distinct_cexp_def;
val r = cml_auto_trans_pre "letrec_recurse_fvs_pre" letrec_recurse_fvs_def;
val r = cml_auto_trans subspt_eq;
val r = cml_auto_trans_pre "split_all_cexp_pre" split_all_cexp_def;
val r = cml_auto_trans_pre "clean_all_cexp_pre" clean_all_cexp_def;
val r = cml_trans_pre "clean_cexp_pre" clean_cexp_def;
val r = cml_auto_trans_pre "transform_cexp_pre" transform_cexp_def;

(*-----------------------------------------------------------------------*
   demands_analysis
 *-----------------------------------------------------------------------*)

(* translated before their callers: the induction for these cannot be
   proved automatically, so they need cml_trans_pre (TODO bad induction) *)
val r = cml_trans_pre "compute_freevars_pre" pure_demands_analysisTheory.compute_freevars_def;
val r = cml_auto_trans_pre "fixpoint1_pre" pure_demands_analysisTheory.fixpoint1_def;
val r = cml_auto_trans_pre "demands_analysis_fun_pre" demands_analysis_fun_def;
val r = cml_trans_pre "demands_analysis_pre" demands_analysis_def;

(*-----------------------------------------------------------------------*
   freshening
 *-----------------------------------------------------------------------*)

val r = cml_trans freshen_return_def;
val r = cml_trans freshen_bind_def;
val r = cml_trans freshen_ignore_bind_def;
val r = cml_trans freshen_mapM_def;
val r = cml_trans fresh_boundvar_def;
val r = cml_trans fresh_boundvars_def;
val r = cml_trans_pre "freshen_aux_pre freshen_aux_list_pre" freshen_aux_def; (* TODO bad induction *)
val r = cml_trans_pre "freshen_cexp_pre" freshen_cexp_def;

(*-----------------------------------------------------------------------*
   inlining TODO various unproved preconditions
 *-----------------------------------------------------------------------*)

val r = cml_trans_pre "dead_let_pre" dead_let_def; (* TODO bad induction *)
val r = cml_auto_trans_pre "boundvars_of_pre" boundvars_of_def; (* TODO bad induction *)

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

val r = cml_trans_pre "inline_all_pre" inline_all_def;
val r = cml_trans_pre "tree_size_heuristic_rec_pre" tree_size_heuristic_rec_def; (* TODO bad induction *)
val r = cml_trans_pre "tree_size_heuristic_pre" tree_size_heuristic_def;
val r = cml_trans_pre "inline_top_level_pre" inline_top_level_def;

(*-----------------------------------------------------------------------*
   ast_to_string
 *-----------------------------------------------------------------------*)

val r = cml_auto_trans_pre "num_to_dec_string_pre" num_to_dec_string_def;

val r = cml_trans_pre "num_to_hex_string_pre" num_to_hex_string_def;

val r = cml_trans ast_to_string_def;
