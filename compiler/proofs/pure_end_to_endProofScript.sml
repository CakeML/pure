(*
   End-to-end correctness for the PureCake compiler
*)
Theory pure_end_to_endProof
Ancestors
  pure_compilerProof backend_itreeProof state_to_cakeProof

Overload cake_compile = ``backend$compile``;

Overload target_configs_ok =
  ``λasm_conf conf (mc,ms).
      backend_config_ok asm_conf conf ∧
      mc_conf_ok mc ∧
      mc_init_ok asm_conf conf mc``

Overload code_in_memory =
  ``λconf (bytes,bitmaps,c') (mc,ms).
      ∃cbspace data_sp.
        installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names
          (backendProof$heap_regs conf.stack_conf.reg_names)
          mc c'.lab_conf.shmem_extra ms``

Overload prunes = ``λpt mt. ∀xs. EVERY ffi_convention xs ⇒
                       ∃ct. itree_rel pt ct ∧ same_up_to_oom F ct mt xs``

Theorem end_to_end_correctness:
  compile_to_ast c s = SOME cake ∧
  cake_compile asm_conf conf cake = SOME code ∧
  target_configs_ok asm_conf conf m ∧
  code_in_memory conf code m
  ⇒ ∃ce ns. string_to_cexp s = SOME (ce,ns) ∧
            prunes (pure_semantics$itree_of (exp_of ce)) (machine_sem_itree m)
Proof
  rw[] >> drule pure_compilerProofTheory.compiler_correctness >>
  strip_tac >> simp[] >> rw[] >>
  PairCases_on `m` >> PairCases_on `code` >> gvs[] >>
  `∀po. safe_itree ffi_convention (itree_semantics po cake)` by simp[] >>
  gvs[ffi_convention_def] >> drule_all itree_compile_correct >>
  strip_tac >> qexists `itree_semantics po cake` >> simp[]
QED

(* Making sure no proofs were cheated on the way here. *)
fun check_tag t = Tag.isEmpty t orelse Tag.isDisk t;
val check_thm = Lib.assert (check_tag o Thm.tag);

val _ = check_thm end_to_end_correctness;
