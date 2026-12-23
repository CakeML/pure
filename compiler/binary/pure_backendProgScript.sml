(*
  Translation of pure-to-cake compiler backend.
 *)
Theory pure_backendProg
Ancestors
  lispProg pure_to_thunk thunk_to_env env_to_state state_to_cake
  pure_to_cake ml_translator[qualified] basisProg[qualified]
Libs
  basis

val _ = translation_extends "lispProg";


val _ = (max_print_depth := 1000);

(* pure_to_thunk *)

val _ = register_type “:'a pure_cexp$cexp”;

val r = cml_trans pure_cexpTheory.dest_Lam_def;
val r = cml_trans pure_cexpTheory.dest_App_def;
val r = cml_trans pure_cexpTheory.SmartLam_def;
val r = cml_trans pure_cexpTheory.SmartApp_def;
val r = cml_trans pure_cexpTheory.is_Lam_def;
val r = cml_trans pure_cexpTheory.Lets_def;

val r = cml_trans var_setTheory.insert_var_def;
val r = cml_trans var_setTheory.insert_vars_def;
val r = cml_trans var_setTheory.invent_var_aux_def;
val r = cml_trans rich_listTheory.REPLICATE;
val r = cml_trans var_setTheory.invent_var_def;
val r = cml_trans FLAT;
val r = cml_trans (var_setTheory.empty_vars_def |> CONV_RULE (RHS_CONV EVAL));

val res = cml_trans_pre "extract_names_pre extract_names_list_pre" pure_namesTheory.extract_names_def;

Theorem extract_names_pre[local]:
  (∀s (e:'a pure_cexp$cexp). extract_names_pre s e) ∧
  (∀s (es:'a pure_cexp$cexp list). extract_names_list_pre s es)
Proof
  ho_match_mp_tac pure_namesTheory.extract_names_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "extract_names_pre_def"]
  \\ gvs []
QED

val _ = extract_names_pre |> update_precondition;

val r = cml_trans pure_namesTheory.pure_names_def;

val r = cml_trans_ho_pre "foldl_pre" FOLDL;

Theorem foldl_pre_thm[local]:
  foldl_pre f_pre f e xs <=>
  !ys x zs. xs = ys ++ x::zs ==> f_pre (FOLDL f e ys) x
Proof
  qid_spec_tac `e` \\ qid_spec_tac `xs` \\ Induct
  \\ simp [Once (fetch "-" "foldl_pre_def")]
  \\ qx_genl_tac [`y`,`e`] \\ eq_tac \\ rw []
  >- (Cases_on `ys` \\ gvs [])
  >- (first_x_assum (qspecl_then [`y::ys`,`x`,`zs`] mp_tac) \\ simp [])
  \\ first_x_assum (qspecl_then [`[]`,`y`,`xs`] mp_tac) \\ simp []
QED

val _ = update_precondition foldl_pre_thm;

val r = cml_trans thunk_cexpTheory.dest_Var_def;
val r = cml_trans thunk_split_Delay_LamTheory.dest_Delay_Lam_def;
val r = cml_trans thunk_split_Delay_LamTheory.letrec_split_def;
val r = cml_trans_pre "split_delayed_lam_pre" thunk_split_Delay_LamTheory.split_Delayed_Lam_def;

Theorem split_delayed_lam_pre[local]:
  ∀e vc maps. split_delayed_lam_pre e vc maps
Proof
  ho_match_mp_tac thunk_split_Delay_LamTheory.split_Delayed_Lam_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "split_delayed_lam_pre_def"]
  \\ gvs [ml_translatorTheory.pair_CASE_UNCURRY, SF ETA_ss]
  \\ rpt strip_tac
  \\ first_x_assum irule \\ gvs [EXISTS_OR_THM]
QED

val _ = split_delayed_lam_pre |> update_precondition;
val r = cml_trans thunk_split_Delay_LamTheory.split_delated_lam_def;

val r = cml_trans thunk_let_forceTheory.can_keep_def;
val r = cml_trans (thunk_let_forceTheory.can_keep_list_def |> REWRITE_RULE [MEMBER_INTRO]);
val r = cml_trans thunk_let_forceTheory.d_Var_def;
val r = cml_trans thunk_let_forceTheory.d_Force_Var_def;
val r = cml_trans thunk_let_forceTheory.let_force_def;
val r = cml_trans thunk_let_forceTheory.simp_let_force_def;

val r = cml_trans pure_to_thunkTheory.mk_delay_def;
val r = cml_trans pure_to_thunkTheory.any_el_def;
val r = cml_trans pure_to_thunkTheory.get_var_name_def;
val r = cml_trans MAP2_DEF;
val r = cml_trans mop_of_mlstring_def;
val r = cml_trans delay_arg_def;
val r = cml_trans monad_to_thunk_def;
val r = cml_trans_pre "to_thunk_pre to_thunk_list_pre" pure_to_thunkTheory.to_thunk_def;

Theorem to_thunk_pre[local]:
  (∀flag s (e:'a pure_cexp$cexp). to_thunk_pre flag s e) ∧
  (∀flag s (es:'a pure_cexp$cexp list). to_thunk_list_pre flag s es)
Proof
  ho_match_mp_tac pure_to_thunkTheory.to_thunk_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "to_thunk_pre_def"]
  \\ gvs []
QED

val _ = to_thunk_pre |> update_precondition;

val r = cml_trans compile_to_thunk_def;

(* thunk_to_env *)

val r = cml_trans env_cexpTheory.Lams_def;
val r = cml_trans env_cexpTheory.Apps_def;
val r = cml_trans thunk_to_envTheory.get_arg_def;
val r = cml_trans thunk_to_envTheory.remove_Delay_def;
val r = cml_trans thunk_to_envTheory.op_to_env_def;
val r = cml_trans thunk_to_envTheory.to_env_def;

(* env_to_state *)

val r = cml_trans pure_configTheory.dest_Message_def;
val r = cml_trans env_cexpTheory.dest_Delay_def;
val r = cml_trans env_cexpTheory.dest_Lam_def;
val r = cml_trans state_cexpTheory.Lets_def;
val r = cml_trans env_to_stateTheory.some_alloc_thunk_def;
val r = cml_trans env_to_stateTheory.update_delay_def;
val r = cml_trans (env_to_stateTheory.Letrec_imm_def |> REWRITE_RULE [MEMBER_INTRO]);
val r = cml_trans env_to_stateTheory.Letrec_split_def;
val r = cml_trans env_to_stateTheory.to_state_def;
val r = cml_trans env_to_stateTheory.compile_def;
val r = cml_trans state_app_unitTheory.unit_apps_def;
val r = cml_trans state_app_unitTheory.any_el_def;
val r = cml_trans state_app_unitTheory.push_app_unit_def;
val r = cml_trans state_app_unitTheory.optimise_app_unit_def;
val r = cml_trans_pre "max_name_pre" state_namesTheory.max_name_def;

Theorem max_name_pre[local]:
  ∀v. max_name_pre v
Proof
  rw [fetch "-" "max_name_pre_def", mlstringTheory.isPrefix_def]
QED

val _ = max_name_pre |> update_precondition;
val r = cml_trans state_namesTheory.list_max_def;
val r = cml_trans state_namesTheory.make_name_def;
val r = cml_trans_pre "give_names_pre" state_namesTheory.give_names_def;

Theorem give_names_pre[local]:
  ∀e. give_names_pre e
Proof
  ho_match_mp_tac state_namesTheory.give_names_ind
  \\ rpt strip_tac
  \\ once_rewrite_tac [fetch "-" "give_names_pre_def"]
  \\ gvs []
  \\ rw [] \\ res_tac
QED

val _ = give_names_pre |> update_precondition;
val r = cml_trans state_namesTheory.give_all_names_def;
val r = cml_trans env_to_stateTheory.compile_to_state_def;

(* state_to_cake *)

val r = cml_trans pure_typingTheory.initial_namespace_def;
val r = cml_trans locationTheory.unknown_loc_def;
val r = cml_trans compile_exndef_def;
val r = cml_trans compile_typedefs_def;
val r = cml_trans compile_namespace_def;
val r = cml_trans pure_configTheory.max_FFI_return_size_def;
val r = cml_trans (state_to_cakeTheory.strle_exp_def |> CONV_RULE (RHS_CONV EVAL));
val r = cml_trans (state_to_cakeTheory.char_list_exp_def |> CONV_RULE (RHS_CONV EVAL));
val r = cml_trans preamble_def;
val r = cml_trans state_to_cakeTheory.cexp_var_prefix_def;
val r = cml_trans state_to_cakeTheory.compile_atomop_def;
val r = cml_trans state_to_cakeTheory.compile_op_def;
val r = cml_trans oEL_def;
val r = cml_trans state_to_cakeTheory.failure_def;
val r = cml_trans state_to_cakeTheory.list_to_exp_def;
val r = cml_trans state_to_cakeTheory.cexp_pat_row_def;
val r = cml_trans state_to_cakeTheory.compile_def;
val r = cml_trans state_to_cakeTheory.final_gc_def;
val r = cml_trans compile_with_preamble_def;

(* compositions *)

val r = cml_trans pure_to_env_def;
val r = cml_trans pure_to_state_def;
val r = cml_trans pure_to_cake_def;
