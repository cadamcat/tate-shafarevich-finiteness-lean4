-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Dither.Cone

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Dither
open NSA Growth Tally HX HX.Obj Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {t : Tilt G}

abbrev Coin := fixed Bool
namespace Tilt
variable (t : Tilt G)
abbrev Mat := t.Col ⟶ᵢ t.Row ⟶ᵢ Coin
instance : Nonempty t.Mat := by (suffices q0 : ∀ (capture : ℕ), Nonempty (Fin (Nat.cast (nat_lit 2) * capture) → Fin capture → Bool) from (by
                                    set_option backward.isDefEq.respectTransparency false in
                                    have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (m t) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (m t)) _
                                      (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :);
                                      have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * m t) _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                      Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Col t) _ (fun i => Fin (Nat.cast 2 * q2 i)) (@Transfer.Prog.models_empty q1) q6 :);
                                      have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (m t) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
                                      have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Row t) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _
                                      (fun ρ => Type) (GermKit.U.standard Type) _ Coin _ (fun i => Bool) q10 (@Transfer.tr_std q1 Type Bool) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :);
                                      have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr (Row t) Coin) _ (fun i => Fin (q2 i) → Bool) q7 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                      ρ.1.2 → ρ.2) _ _ q13 :); have q16 := (Transfer.finish _ _ (Transfer.tr_nonempty (Mat t) _ q14) (fun (q15 : ShelfModel.Sample) => q0 (q2 q15)) :); (Transfer.doneBase q1 _ q16 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
                                    exact Transfer.doneClose _ _ q19); intro capture); infer_instance
abbrev Goal (V : C.Obj) := Πₕ _ : t.Row, V
abbrev Deck (V : C.Obj) := Πₕ _ : t.Col, V

def tail (V : C.Obj) (i : ℕˢ) : (t.Goal V).Sub :=
  Sub.pi (fun k => if hval k < i then ⊥ else ⊤)
theorem legal_tail : Legal (t.tail (C := C)) := by unfold tail; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi J_1) (legal_auto (Row t) J_1)) (plot_proof fun i =>
                                                     instSmallRow t)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_fun
  fun J_2 r_1 x_2 a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ)
  (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (m t)) J_2) ‹Plot x_2›))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Sub.legal_bot J_2) (Plot.app
  (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Sub.legal_top J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))))
end Tilt

def inj (V : C.Obj) (i : t.Row) : V ⟶ₕ t.Goal V := Hom.single (fun _ => V) i
theorem legal_inj : Legal (inj (t := t) (C := C)) := by unfold inj; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J_1) (legal_auto (Tilt.Row t) J_1)) (plot_proof
                                                          fun i => Tilt.instSmallRow t)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                          (plot_id J_2))))) ‹Plot x_1›

theorem tail_disjoint (i : t.Row) :
    (inj V i).preimage (t.tail V (hval i+1)) = ⊥ := by
  unfold inj Tilt.tail
  rw [Hom.preimage_single_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J)
    (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
                (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Tilt.m t)) J) ‹Plot x›))) (legal_auto (hval i + 1) J))) (legal_auto ⊥ J) (legal_auto ⊤ J)), if_pos (by 
                                         (suffices q0 : ∀ (capture : ℕ) (i : Fin capture), i.val < i.val + 1 from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2
                                               (q4.run i))) (q6 : Rep q4.stage i q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                               (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Tilt.m t)) _ i _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
                                               (Tilt.m t) i) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :);
                                               have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q10 (@Transfer.tr_std _ ℕ _)) :);
                                               have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q5 i).val + 1) q10 q11 :); have q13 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                               ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => q0 (q2 (q4.run q14)) (q5 q14) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q13 q15) :) :);
                                               (Transfer.discharge _ _ (Tilt.Row t) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                             exact Transfer.doneClose _ _ q21); clear i; intro capture i); omega)]

theorem tail_step (i : t.Row) :
    t.tail V (hval i) = (inj V i).image ⊤ ⊔ t.tail V (hval i+1) := by
  unfold inj Tilt.tail
  apply le_antisymm
  · rw [Sub.le_iff]
    intro x hx
    rw [Sub.mem_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2)
                                                                                                (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J)
                                                                                                (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
                                                                                                (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Tilt.m t)) J) ‹Plot x›))) (legal_auto
                                                                                                (hval i) J))) (legal_auto ⊥ J) (legal_auto ⊤ J))] at hx
    refine Sub.mem_sup.mpr ⟨_,(Hom.single (fun _ => V) i).mem_image_of_mem (Sub.mem_top (x := x.eval i)),
      _, ?_, add_sub_cancel ..⟩
    rw [Sub.mem_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2)
                                                                                                (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J)
                                                                                                (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
                                                                                                (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Tilt.m t)) J) ‹Plot x›))) (legal_auto
                                                                                                (hval i + 1) J))) (legal_auto ⊥ J) (legal_auto ⊤ J))]
    intro k
    split_ifs with h
    · rw [El.eval_sub, Hom.eval_single]
      split_ifs with e
      · subst k; simp
      · rw [sub_zero]
        simpa [if_pos (show hval k < hval i by (suffices q0 : ∀ (capture : ℕ) (k i : Fin capture), k.val < i.val + 1 → ¬k = i → k.val < i.val from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q45 := fun (q1 : ShelfModel.Stage) => have q43 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q41 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin
                                                     (q2 (q4.run i))) (q6 : Rep q4.stage k q5) => have q39 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage i q8) =>
                                                     have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                     (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Tilt.m t)) _ k _ (fun i => q5 (q7.run i)) q10 (Rep.reidx q6 q7) :);
                                                     have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Tilt.m t) k) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval k) _ (fun i => (q5
                                                     (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Tilt.m t)) _ i _ q8 q10 q9 :);
                                                     have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Tilt.m t) i) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q8 i).val)
                                                     (@Transfer.Prog.models_empty q7.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std q7.stage ℕ 1) :);
                                                     have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _
                                                     (fun i => (q8 i).val + 1) q13 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q38 := (fun (q21 : Reidx q7.stage)
                                                     (q22 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q21.run i))).val < (q8 (q21.run i)).val + 1) => have q36 := (fun (q23 : Reidx q21.stage) (q24 : ∀ (i : ShelfModel.Sample), ¬q5 (q7.run
                                                     (q21.run (q23.run i))) = q8 (q21.run (q23.run i))) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q21) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q4.run (q7.run (q21.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                                     (HFin (Tilt.m t)) _ k _ (fun i => q5 (q7.run (q21.run (q23.run i)))) q26 (Rep.reidx (Rep.reidx (Rep.reidx q6 q7) q21) q23) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (@hval._proof_1 (Tilt.m t) k) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval k) _ (fun i => (q5 (q7.run (q21.run (q23.run i)))).val)
                                                     (@Transfer.Prog.models_empty q23.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Tilt.m t) i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q26
                                                     (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q8 q9 q21) q23)) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q8 (q21.run
                                                     (q23.run i))).val) q29 q30 :); have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q31 :); have q34 := (fun (q33 : ShelfModel.Sample) => q0 _ _ _ (q22 (q23.run q33))
                                                     (q24 q33) :); (Transfer.doneBase q23.stage _ (Transfer.finish _ _ q32 q34) :) :); (Transfer.dischargeProof _ _ _ e _ (@Transfer.tr_not _ _ _ (@Transfer.tr_eq _ _ _ k i _ _
                                                     (@Rep.reidx _ _ _ k _ (Rep.reidx q6 q7) q21) (@Rep.reidx _ _ _ i q8 q9 q21))) q36 :) :); (Transfer.dischargeProof _ _ _ h _ q20 q38 :) :); (Transfer.discharge _ _ (Tilt.Row t) _ _
                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q39 :) :);
                                                     (Transfer.discharge _ _ (Tilt.Row t) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q41 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q43 :)
                                                   exact Transfer.doneClose _ _ q45); clear i hx k h e; intro capture k i h e); omega)] using hx k
    · exact Sub.mem_top
  · refine sup_le ?_ (Sub.pi_mono (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J)
    (hV := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
                (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Tilt.m t)) J) ‹Plot x›))) (legal_auto (hval i) J))) (legal_auto ⊥ J) (legal_auto ⊤ J)) ?_)
    · rw [Hom.image_le,Hom.preimage_single_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J)
        (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                    ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Tilt.m t)) J) ‹Plot x›))) (legal_auto (hval i) J))) (legal_auto ⊥ J) (legal_auto ⊤ J)),if_neg
        (lt_irrefl _)]
    · intro k
      split_ifs with h g g <;> try simp
      exfalso
      (suffices q0 : ∀ (capture : ℕ) (k i : Fin capture), ¬k.val < i.val + 1 → k.val < i.val → False from (by
          set_option backward.isDefEq.respectTransparency false in
          have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q38 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
            (q6 : Rep q4.stage k q5) => have q36 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage i q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
            (Tilt.m t) _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Tilt.m t)) _ k _ (fun i => q5
            (q7.run i)) q10 (Rep.reidx q6 q7) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Tilt.m t) k) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval k) _ (fun i => (q5
            (q7.run i)).val) (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Tilt.m t)) _ i _ q8 q10 q9 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1
            (Tilt.m t) i) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q8 i).val) (@Transfer.Prog.models_empty q7.stage) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ 1 _ (fun i => 1) q16 (@Transfer.tr_std q7.stage ℕ 1) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
            (fixed ℕ) _ (hval i + 1) _ (fun i => (q8 i).val + 1) q13 q18 :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q19 :); have q34 := (fun (q21 : Reidx q7.stage) (q22 : ∀ (i : ShelfModel.Sample), ¬(q5 (q7.run
            (q21.run i))).val < (q8 (q21.run i)).val + 1) => have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Tilt.m t) k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
            (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q21)) (@Rep.reidx _ _ _ k _ (Rep.reidx q6 q7) q21)) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval k) _
            (fun i => (q5 (q7.run (q21.run i))).val) (@Transfer.Prog.models_empty q21.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Tilt.m t) i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q4) q7) q21)) (@Rep.reidx _ _ _ i q8 q9 q21)) :);
            have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q8 (q21.run i)).val) q24 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q26 :); have q33 := (fun
            (q28 : Reidx q21.stage) (q29 : ∀ (i : ShelfModel.Sample), (q5 (q7.run (q21.run (q28.run i)))).val < (q8 (q21.run (q28.run i))).val) => have q31 := (fun (q30 : ShelfModel.Sample) => q0 _ _ _ (q22 (q28.run q30)) (q29 q30) :);
            have q32 := (Transfer.finish _ _ (@Transfer.tr_const q28.stage False) q31 :); (Transfer.doneBase q28.stage _ q32 :) :); (Transfer.dischargeProof _ _ _ g _ q27 q33 :) :); (Transfer.dischargeProof _ _ _ h _
            (Transfer.tr_not _ _ q20) q34 :) :); (Transfer.discharge _ _ (Tilt.Row t) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx q1 _ _ _ q2 q3 q4))) q36 :) :); (Transfer.discharge _ _ (Tilt.Row t) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
            (@Transfer.Prog.models_empty q1) q3)) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q40 :)
          exact Transfer.doneClose _ _ q42); clear i k h g; intro capture k i h g); omega

/-- Rank up to first i rows. -/
def through (X : (t.Goal V).Sub) (i : ℕˢ) := X.leak (t.tail V i)

/-- Kernel when going back one row, seen as a cut on the new row. -/
def line (X : (t.Goal V).Sub) (i : t.Row) :=
  (inj V i).preimage (X ⊔ t.tail V (hval i+1))

theorem legal_through : Legal (through (t := t) (V := V)) := by unfold through; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J_1) (legal_auto (Tilt.Goal t V) J_1)) (Plot.app
                                                                  (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Tilt.legal_tail t J_1) (legal_auto V J_1)) ‹Plot x_1›)
theorem legal_line : Legal (line (t := t) (V := V)) := by unfold line; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_1) (legal_auto V J_1)) (legal_auto
                                                            (Tilt.Goal t V) J_1)) (Plot.app (Plot.app (legal_inj J_1) (legal_auto V J_1)) ‹Plot x_1›)) (Plot.app (Plot.app (Plot.app (Sub.legal_sup J_1) (legal_auto (Tilt.Goal t V) J_1))
  (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (Tilt.legal_tail t J_1) (legal_auto V J_1)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ =>
  ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
  (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Tilt.m t)) J_1) ‹Plot x_1›))) (legal_auto 1 J_1)))))

theorem jump (X : (t.Goal V).Sub) (i : t.Row) :
    through X (hval i+1) - through X (hval i) = (line X i).dim := by
  have h := (inj V i).leak_image ⊤ (t.tail V (hval i+1))
  have e := (inj V i).leak_image ⊤ (X ⊔ t.tail V (hval i+1))
  rw [tail_disjoint,Sub.leak_bot,Sub.dim_top,Sub.leak_eq,← tail_step] at h
  rw [Sub.top_leak,Sub.leak_eq,sup_left_comm,← tail_step] at e
  unfold through line
  rw [Sub.leak_eq, Sub.leak_eq]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Tilt.tail t V (hval i + 1)
   let q3 := Sub.dim (X ⊔ q2)
   let q4 := Sub.dim q2
   let q5 := q3 - q4
   let q6 := Sub.dim (X ⊔ Tilt.tail t V (hval i))
   let q7 := Sub.dim (Tilt.tail t V (hval i))
   let q8 := q6 - q7
   let q9 := q5 - q8
   let q10 := Sub.dim (Hom.preimage (inj V i) (X ⊔ q2))
   have q11 := @Scale.instIsStrictOrderedRingR G
   let q12 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q11 }
   let q13 := Tropic.Op.sub q12 q9 q10
   let q14 := Tropic.Op.sub q12 (q7 - q4) (dim V)
   let q15 := dim V - q10
   let q16 := Tropic.Op.sub q12 (Sub.dim (X ⊔ Tilt.tail t V (hval i)) - q3) q15
   let q17 : (Tropic.Basis q12) := { base := 31, env := Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q5) (Tropic.fork q12 1 (fun h => q4) fun h => q3)) (Tropic.fork q12 4 (Tropic.fork q12 3 (fun h => q8) fun h => q7)
                                       (Tropic.fork q12 5 (fun h => q6) fun h => q9))) (Tropic.fork q12 10 (Tropic.fork q12 8 (Tropic.fork q12 7 (fun h => q13) fun h => q10) (Tropic.fork q12 9 (fun h => q7 - q4) fun h => q14))
     (Tropic.fork q12 12 (Tropic.fork q12 11 (fun h => dim V) fun h => Sub.dim (X ⊔ Tilt.tail t V (hval i)) - q3) (Tropic.fork q12 13 (fun h => q15) fun h => q16))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q17 0 q5 31 rfl rfl) _ _ (Tropic.spot_intro q12 q17 1 q4 31 rfl rfl) _ _ (Tropic.spot_intro q12 q17 2 q3 31 rfl rfl) (Tropic.Op.subRow q12 q3 q4)
   have q19 := Tropic.Lin.radd q12 q17 q8 (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q12 q17 3 q8 31 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q12 q17 4 q7 31 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 31 5))
     (Tropic.spot_intro q12 q17 5 q6 31 rfl rfl) (Tropic.Op.subRow q12 q6 q7)
   have q20 := Tropic.Lin.rzNeg q12 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20) _ (@Tropic.Lin.rzPlus q12 q17 _ (@Tropic.Lin.radd q12 q17 q9 _ (@Tropic.spot_intro q12 q17 6 q9 31 rfl rfl) q8 _ (Tropic.spot_intro q12 q17 3 q8 31 rfl rfl) q5 _
     (Tropic.spot_intro q12 q17 0 q5 31 rfl rfl) (@Tropic.Op.subRow q12 q5 q8)) _ (@Tropic.Lin.radd q12 q17 q13 _ (@Tropic.spot_intro q12 q17 7 q13 31 rfl rfl) q10 _ (@Tropic.spot_intro q12 q17 8 q10 31 rfl rfl) q9 _
     (@Tropic.spot_intro q12 q17 6 q9 31 rfl rfl) (@Tropic.Op.subRow q12 q9 q10)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q17 _ (@Tropic.Lin.radd q12 q17 _ _ (@Tropic.spot_intro q12 q17 9 _ 31 rfl rfl) q4 _ (Tropic.spot_intro q12 q17 1 q4 31 rfl rfl) q7 _ (Tropic.spot_intro q12 q17 4 q7 31 rfl rfl)
     (@Tropic.Op.subRow q12 q7 q4))) _ (@Tropic.Lin.rzNeg q12 q17 _ (@Tropic.Lin.radd q12 q17 q14 _ (@Tropic.spot_intro q12 q17 10 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q17 11 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro q12 q17 9 _ 31 rfl rfl) (@Tropic.Op.subRow q12 _ _)))
   have q23 := Tropic.Lin.radd q12 q17 q15 (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro q12 q17 13 q15 31 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q12 q17 8 q10 31 rfl rfl) (dim V) (Tropic.Pack.spot
     (Nat.pow 31 11)) (Tropic.spot_intro q12 q17 11 (dim V) 31 rfl rfl) (Tropic.Op.subRow q12 (dim V) q10)
   have q24 := Tropic.Lin.rzNeg q12 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) q23
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q17 14 q16 31 rfl rfl) _ _ (Tropic.spot_intro q12 q17 13 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q17 12 _ 31 rfl rfl) (@Tropic.Op.subRow q12 _ q15)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q17 _ _ (@Tropic.spot_intro q12 q17 12 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q12 q17 2 q3 31 rfl rfl) q6 _ (Tropic.spot_intro q12 q17 5 q6 31 rfl rfl)
     (@Tropic.Op.subRow q12 q6 q3)) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
   have q27 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q26)
   have q28 := @Iff.mp _ (Tropic.Good q12 false false q14) (@Tropic.Op.eqSub q12 _ _) h
   have q29 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q12 q17 10 q14 31 rfl rfl) q28
   have q30 := @Iff.mp _ (Tropic.Good q12 false false q16) (@Tropic.Op.eqSub q12 _ q15) e
   have q31 := Tropic.Lin.ofGood _ _ false q13 true _ _ (Tropic.spot_intro q12 q17 14 q16 31 rfl rfl) q30
   have q32 := Tropic.Lin.plus q12 q17 false q13 (Tropic.Pack.spot (Nat.pow 31 10)) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q31
   have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q27) _ q32
   have q38 := fun (q1 : ¬q9 = q10) => have q36 := (fun (q34 : Tropic.Good q12 false false q13) => q1 (@Iff.mpr _ _ (@Tropic.Op.eqSub q12 q9 q10) q34) :);
     (Tropic.Lin.finish q12 q17 false q13 false (Tropic.Pack.spot (Nat.pow 31 7)) (@Tropic.spot_intro _ _ 7 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot
        (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) q33 0 (@Tropic.checked q12 q17 _ 31 rfl rfl) q36 :)
   exact byContradiction q38)

theorem final_rank (X : (t.Goal V).Sub) : through X t.m = X.dim := by
  have h : t.tail V t.m = ⊥ := by
    unfold Tilt.tail
    convert! Sub.pi_bot (A := fun (_ : t.Row) => V)
    ext i : 1
    rw [if_pos (by (suffices q0 : ∀ (capture : ℕ) (x : Fin capture), x.val < capture from (by
                       set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i)))
                         (q6 : Rep q4.stage qi1 q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                         have q8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Tilt.m t)) _ qi1 _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Tilt.m t) qi1) _ q8 :);
                         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval qi1) _ (fun i => (q5 i).val) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                         (Tilt.m t) _ (fun i => q2 (q4.run i)) q10 (Rep.reidx q3 q4) :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q11 :); have q14 := (fun (q13 : ShelfModel.Sample) => q0 (q2 (q4.run q13))
                         (q5 q13) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q12 q14) :) :); (Transfer.discharge _ _ (Tilt.Row t) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                         (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :)
                       exact Transfer.doneClose _ _ q20); rename_i qc0; clear qc0; intro capture _); omega)]
  rw [through,h,Sub.leak_bot]
/-- Row gain on X plus rank gain Z to Y pays for
the join of U and the old row kernel, if U (supported at
the new row) is in the span of X and Y. -/
theorem cross (X Y Z : (t.Goal V).Sub) (i : t.Row) (U : V.Sub)
    (common : Z ≤ X ⊓ Y) (add : (inj V i).image U ≤ X ⊔ Y) :
    (U ⊔ line Z i).dim ≤
      (through X (hval i+1) - through X (hval i)) +
      (through Y (hval i+1) - through Z (hval i+1)) := by
  have zx : Z ≤ X := common.trans inf_le_left
  have zy : Z ≤ Y := common.trans inf_le_right
  have a : U ⊔ line Z i ≤ line (X ⊔ Y) i :=
    sup_le (Hom.image_le.mp (add.trans le_sup_left))
      (Hom.preimage_mono _ (sup_le_sup_right (zx.trans le_sup_left) _))
  apply (Sub.dim_mono a).trans
  rw [← jump]
  have b : through X (hval i) ≤ through (X ⊔ Y) (hval i) := Sub.leak_mono_left le_sup_left _
  let T := t.tail V (hval i+1)
  have s := (X ⊔ T).dim_inf_add_sup (Y ⊔ T)
  have q := Sub.dim_mono (le_inf (sup_le_sup_right zx T) (sup_le_sup_right zy T))
  rw [sup_sup_sup_comm,sup_idem] at s
  unfold through at b ⊢
  simp only [Sub.leak_eq] at b ⊢
  unfold T at s q
  linarith only [s,q,b]

def col (V : C.Obj) (A : t.Mat) (j : t.Col) : V ⟶ₕ t.Goal V :=
  Hom.pi (fun i => if A j i = std true then Hom.id V else 0)

theorem legal_col : Legal (col (C := C) (t := t)) := by unfold col; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pi J_2)
                                                          (legal_auto (Tilt.Row t) J_2)) (plot_proof fun i => Tilt.instSmallRow t)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                          (legal_ieval_const r_1 J_2) (plot_id J_2))))) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                          (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_fun fun J_3 r_2 x_3 a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_3)
  (legal_auto Coin J_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_3) (legal_auto (Tilt.Row t) J_3)) (legal_auto Coin J_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_3) (legal_auto (Tilt.Col t) J_3)) (legal_auto
  (Tilt.Row t ⟶ᵢ Coin) J_3)) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) ‹Plot x_3›)) (legal_auto (std true) J_3)) (Plot.app (Hom.legal_id J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))) (Plot.app (Plot.app (Hom.legal_zero J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
  (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))

def toggle {I J : NSA.Obj.{0}} (i : I) (j : J) (A : J ⟶ᵢ I ⟶ᵢ Coin) :
    J ⟶ᵢ I ⟶ᵢ Coin := Transfer.Prog.read
      ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2)) × (delta% (delta% ρ.1).2)) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Bool)) (fun ρ =>
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) → Bool) (fun ρ k l => if k = (delta% (delta% (delta% ρ.1).1).2) ∧ l = (delta% (delta% ρ.1).2) then !(delta% ρ.2) k l else
      (delta% ρ.2) k l) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2)) × (delta% (delta% ρ.1).2)) (fun ρ =>
      (delta% (delta% (delta% (delta% ρ.1).1).1).2) → (delta% (delta% (delta% ρ.1).1).2) → Bool) (Arr J (Arr I Coin)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (delta% (delta% ρ.1).2)) (fun ρ =>
      (delta% (delta% ρ.1).2)) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2)) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) I) j) i) A) (Arr J (Arr I Coin)) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           let q16 := Arr I Coin
                           have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q34 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → q2 (q4.run i))
                             (q6 : Rep q4.stage j q5) => have q32 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q4.stage I q7) => have q31 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → q7 (q9.run i))
                             (q11 : Rep q9.stage i q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx
                             (Rep.reidx q3 q4) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q8 q9) :);
                             have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Coin _ (fun i => Bool) q13 (@Transfer.tr_std q9.stage Type Bool) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 → ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => q7 (q9.run i) → Bool) q12 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 → ρ.2) _ _ q17 :); have q30 := (fun (q19 : Reidx q9.stage) (q20 : (i : ShelfModel.Sample) → q2 (q4.run (q9.run (q19.run i))) → q7 (q9.run (q19.run i)) → Bool) (q21 : Rep q19.stage A q20) =>
                             have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q4.run (q9.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
                             (Rep.reidx q3 q4) q9) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q7 (q9.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q8 q9) q19) :);
                             have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ j _ (fun i => q5 (q9.run (q19.run i))) q23 (Rep.reidx (Rep.reidx q6 q9) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _
                             (fun i => q10 (q19.run i)) q24 (Rep.reidx q11 q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) (Arr J q16) _ A _ q20 q25 q21 :); have q27 := (Transfer.Prog.models_push _
                             (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => q7 (q9.run (q19.run i)) → Bool) q22 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                             (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q8 q9) q19)) (@Transfer.tr_std _ Type Bool))) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (@Transfer.Prog.fits q19.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2 → Bool)) (fun ρ =>
                             ρ.1.1.1.1.2 → ρ.1.1.1.2 → Bool) (fun ρ k l => if k = ρ.1.1.2 ∧ l = ρ.1.2 then !ρ.2 k l else ρ.2 k l) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                             ρ.1.1.1.2 → ρ.1.1.2 → Bool) (Arr J q16) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J
                             (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) I) j) i) A) (Arr J q16)
                             (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q9.run (q19.run i)))⟩, q7 (q9.run (q19.run i))⟩, q5 (q9.run (q19.run i))⟩, q10 (q19.run i)⟩, q20 i⟩) q26 q28 :); (Transfer.doneBase q19.stage _ q29 :) :);
                             (Transfer.discharge _ _ (Arr J q16) _ _ q18 q30 :) :); (Transfer.discharge _ _ _ _ _ q8 q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage (Type 1) Type) q32 :) :);
                             (Transfer.discharge _ _ _ _ _ q3 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q35 :)
                           exact Transfer.doneClose _ _ q37))

theorem toggle_bij (i : t.Row) (j : t.Col) : Function.Bijective (toggle i j) := by
  apply Function.Involutive.bijective
  intro A
  (suffices q0 : ∀ (capture : ℕ), ∀ (x7 : Fin (Nat.cast (nat_lit 2) * capture)), ∀ (x8 : Fin capture), ∀ (x9 : Fin (Nat.cast (nat_lit 2) * capture) → Fin capture → Bool), @Eq (Fin (Nat.cast (nat_lit 2) * capture) → Fin capture → Bool) (fun
     (k : Fin (Nat.cast (nat_lit 2) * capture)) => fun (l : Fin capture) => @ite Bool (k = x7 ∧ l = x8) (@instDecidableAnd (k = x7) (l = x8) (propDecidable (k = x7)) (propDecidable (l = x8))) (@not ((fun (k : Fin (@HMul.hMul Nat Nat Nat
     (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) (l : Fin capture) => @ite Bool (And (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x7)
     (@Eq (Fin capture) l x8)) (@instDecidableAnd (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x7) (@Eq (Fin capture) l x8) (propDecidable (@Eq (Fin
     (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x7)) (propDecidable (@Eq (Fin capture) l x8))) (not (x9 k l)) (x9 k l)) k l)) ((fun (k : Fin (@HMul.hMul Nat Nat Nat
     (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) (l : Fin capture) => @ite Bool (And (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x7)
     (@Eq (Fin capture) l x8)) (@instDecidableAnd (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x7) (@Eq (Fin capture) l x8) (propDecidable (@Eq (Fin
     (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x7)) (propDecidable (@Eq (Fin capture) l x8))) (not (x9 k l)) (x9 k l)) k l)) x9 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q16 := GermKit.U.standard Type
      let q23 := Arr (Tilt.Row t) Coin
      let q29 := Arr (Tilt.Col t) q23
      let q50 := toggle i j A
      let q59 := Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Tilt.Row t) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Tilt.Col t) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty (Tilt.Col t)) (Tilt.Row t)) j) i
      have q68 := fun (q30 : ShelfModel.Stage) => have q66 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 (Tilt.Col t) q31) => have q65 := (fun (q33 : Reidx q30) (q34 : (i : ShelfModel.Sample) → q31 (q33.run i))
        (q35 : Rep q33.stage j q34) => have q63 := (fun (q36 : ShelfModel.Sample → Type) (q37 : Rep q33.stage (Tilt.Row t) q36) => have q62 := (fun (q38 : Reidx q33.stage) (q39 : (i : ShelfModel.Sample) → q36 (q38.run i))
        (q40 : Rep q38.stage i q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Col t) _ (fun i => q31 (q33.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q32 q33) q38) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Row t) _ (fun i => q36 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q37 q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q16 _ Coin _ (fun i => Bool) q42 (@Transfer.tr_std q38.stage Type Bool) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q23 _
        (fun i => q36 (q38.run i) → Bool) q41 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q61 := (fun (q47 : Reidx q38.stage) (q48 : (i : ShelfModel.Sample) → q31 (q33.run (q38.run
        (q47.run i))) → q36 (q38.run (q47.run i)) → Bool) (q49 : Rep q47.stage q50 q48) => have q51 := (Rep.reidx (Rep.reidx (Rep.reidx q32 q33) q38) q47 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Col t) _
        (fun i => q31 (q33.run (q38.run (q47.run i)))) (@Transfer.Prog.models_empty q47.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Row t) _ (fun i => q36 (q38.run (q47.run i))) q52 (Rep.reidx
        (Rep.reidx q37 q38) q47) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Col t) _ j _ (fun i => q34 (q38.run (q47.run i))) q53 (Rep.reidx (Rep.reidx q35 q38) q47) :); have q55 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) (Tilt.Row t) _ i _ (fun i => q39 (q47.run i)) q54 (Rep.reidx q40 q47) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) q29 _ q50 _ q48 q55 q49 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q23 _ (fun i => q36 (q38.run (q47.run i)) → Bool) q52 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q16 _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q16 _ _ _ _ (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q37 q38) q47)) (@Transfer.tr_std _ Type Bool))) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :);
        have q60 := (@Transfer.Prog.fits q47.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2 → Bool)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Bool) (fun ρ k l =>
        if k = ρ.1.1.2 ∧ l = ρ.1.2 then !ρ.2 k l else ρ.2 k l) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) q29 q59 q50) q29 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q31
        (q33.run (q38.run (q47.run i)))⟩, q36 (q38.run (q47.run i))⟩, q34 (q38.run (q47.run i))⟩, q39 (q47.run i)⟩, q48 i⟩) q56 q58 :); (Transfer.doneBase q47.stage _ q60 :) :); (Transfer.discharge _ _ q29 _ _ q46 q61 :) :);
        (Transfer.discharge _ _ _ _ _ q37 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33.stage (Type 1) Type) q63 :) :); (Transfer.discharge _ _ _ _ _ q32 q65 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q66 :)
      have q112 := fun (q76 : ShelfModel.Stage) => have q110 := (fun (q77 : ShelfModel.Sample → Type) (q78 : Rep q76 (Tilt.Col t) q77) => have q109 := (fun (q79 : Reidx q76) (q80 : (i : ShelfModel.Sample) → q77 (q79.run i))
        (q81 : Rep q79.stage j q80) => have q107 := (fun (q82 : ShelfModel.Sample → Type) (q83 : Rep q79.stage (Tilt.Row t) q82) => have q106 := (fun (q84 : Reidx q79.stage) (q85 : (i : ShelfModel.Sample) → q82 (q84.run i))
        (q86 : Rep q84.stage i q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Col t) _ (fun i => q77 (q79.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q78 q79) q84) :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Row t) _ (fun i => q82 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q83 q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q16 _ Coin _ (fun i => Bool) q88 (@Transfer.tr_std q84.stage Type Bool) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q23 _
        (fun i => q82 (q84.run i) → Bool) q87 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q105 := (fun (q93 : Reidx q84.stage) (q94 : (i : ShelfModel.Sample) → q77 (q79.run (q84.run
        (q93.run i))) → q82 (q84.run (q93.run i)) → Bool) (q95 : Rep q93.stage A q94) => have q96 := (Rep.reidx (Rep.reidx (Rep.reidx q78 q79) q84) q93 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Col t) _
        (fun i => q77 (q79.run (q84.run (q93.run i)))) (@Transfer.Prog.models_empty q93.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Row t) _ (fun i => q82 (q84.run (q93.run i))) q97 (Rep.reidx
        (Rep.reidx q83 q84) q93) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Col t) _ j _ (fun i => q80 (q84.run (q93.run i))) q98 (Rep.reidx (Rep.reidx q81 q84) q93) :); have q100 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) (Tilt.Row t) _ i _ (fun i => q85 (q93.run i)) q99 (Rep.reidx q86 q93) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) q29 _ A _ q94 q100 q95 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q23 _ (fun i => q82 (q84.run (q93.run i)) → Bool) q97 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q16 _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q16 _ _ _ _ (@Transfer.Prog.models_empty q93.stage) (Rep.reidx (Rep.reidx q83 q84) q93)) (@Transfer.tr_std _ Type Bool))) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q102 :);
        have q104 := (@Transfer.Prog.fits q93.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2 → Bool)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Bool) (fun ρ k l =>
        if k = ρ.1.1.2 ∧ l = ρ.1.2 then !ρ.2 k l else ρ.2 k l) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) q29 q59 A) q29 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q77
        (q79.run (q84.run (q93.run i)))⟩, q82 (q84.run (q93.run i))⟩, q80 (q84.run (q93.run i))⟩, q85 (q93.run i)⟩, q94 i⟩) q101 q103 :); (Transfer.doneBase q93.stage _ q104 :) :); (Transfer.discharge _ _ q29 _ _ q92 q105 :) :);
        (Transfer.discharge _ _ _ _ _ q83 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79.stage (Type 1) Type) q107 :) :); (Transfer.discharge _ _ _ _ _ q78 q109 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76 (Type 1) Type) q110 :)
      have q127 := fun (q1 : ShelfModel.Stage) => have q125 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
        (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q124 := (fun (q7 : Reidx q1)
        (q8 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q7.run i))) (q9 : Rep q7.stage j q8) => have q122 := (fun (q10 : Reidx q7.stage) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q7.run (q10.run i)))) (q12 : Rep q10.stage i q11) =>
        have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q7) q10)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i =>
        Nat.cast 2 * q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _
        (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q7.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q7.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Row t) _
        (fun i => Fin (q2 (q7.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ Coin _ (fun i => Bool) q20 (@Transfer.tr_std q10.stage Type Bool) :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q23 _ (fun i => Fin (q2 (q7.run (q10.run i))) → Bool) q17 q22 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q121 := (fun (q26 : Reidx q10.stage) (q27 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q7.run (q10.run (q26.run i)))) → Fin (q2 (q7.run (q10.run
        (q26.run i)))) → Bool) (q28 : Rep q26.stage A q27) => have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q26)) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q2 (q7.run (q10.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q70 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q7.run (q10.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q71 :); have q73 := (Transfer.Prog.models_push _
        (fun ρ => Type) q16 _ (Tilt.Row t) _ (fun i => Fin (q2 (q7.run (q10.run (q26.run i))))) q72 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q26))) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Col t) _ j _ (fun i => q8 (q10.run (q26.run i))) q73 (@Rep.reidx _ _ _ j _
        (@Rep.reidx _ _ _ j q8 q9 q10) q26) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Row t) _ i _ (fun i => q11 (q26.run i)) q74 (Rep.reidx q12 q26) :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q112) _ (@Transfer.Prog.models_push _ _ _ q29 q59 A _ q27 q75 q28) :); have q114 := (@Transfer.Prog.models_push q26.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
        ρ.1.1.1.2 → ρ.1.1.2 → Bool) q29 q59 q50 (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q7.run (q10.run (q26.run i))))⟩, Fin (q2 (q7.run (q10.run (q26.run i))))⟩, q8 (q10.run (q26.run i))⟩, q11 (q26.run i)⟩) (fun
        (x48 : ShelfModel.Sample) => fun (k : Fin (Nat.cast 2 * q2 (q7.run (q10.run (q26.run x48))))) => fun (l : Fin (q2 (q7.run (q10.run (q26.run x48))))) => @ite Bool (k = q8 (q10.run (q26.run x48)) ∧ l = q11 (q26.run x48))
        (@instDecidableAnd (k = q8 (q10.run (q26.run x48))) (l = q11 (q26.run x48)) (propDecidable (k = q8 (q10.run (q26.run x48)))) (propDecidable (l = q11 (q26.run x48)))) (!q27 x48 k l) (q27 x48 k l)) q75 q113 :);
        have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ q114 :); have q116 := (Transfer.tr_eq _ _ (toggle i j q50) _ _ _ q115 q28 :); have q119 := (fun (q117 : ShelfModel.Sample) => q0 (q2 (q7.run (q10.run
        (q26.run q117)))) (q8 (q10.run (q26.run q117))) (q11 (q26.run q117)) (q27 q117) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q116 q119) :) :); (Transfer.discharge _ _ q29 _ _ q25 q121 :) :); (Transfer.discharge _ _
        (Tilt.Row t) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q7))) q122 :) :); (Transfer.discharge _ _
        (Tilt.Col t) _ _ q6 q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q125 :)
      exact Transfer.doneClose _ _ q127); clear i j A; intro capture j i A); funext; simp only []; split_ifs <;> simp

theorem toggle_col (i : t.Row) (j : t.Col) (A : t.Mat) (k : t.Col) (h : k ≠ j) :
    col V (toggle i j A) k = col V A k := by
  have e : toggle i j A k = A k := by (suffices q0 : ∀ (capture : ℕ), ∀ (x12 : Fin (Nat.cast (nat_lit 2) * capture)), ∀ (x13 : Fin (Nat.cast (nat_lit 2) * capture)), (¬x12 = x13) → ∀ (x15 : Fin capture), ∀ (x16 : Fin (Nat.cast
                                         (nat_lit 2) * capture) → Fin capture → Bool), @Eq (Fin capture → Bool) ((fun (k : Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture))
                                         (l : Fin capture) => @ite Bool (And (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x13) (@Eq (Fin capture) l x15))
                                         (@instDecidableAnd (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x13) (@Eq (Fin capture) l x15) (propDecidable (@Eq (Fin
                                         (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x13)) (propDecidable (@Eq (Fin capture) l x15))) (not (x16 k l)) (x16 k l)) x12)
                                         (x16 x12) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q5 := 2 * Tilt.m t
                                          let q28 := GermKit.U.standard Type
                                          let q33 := Arr (Tilt.Row t) Coin
                                          have q39 := @ieval._proof_1 (Tilt.Col t) q33 (toggle i j A) k
                                          let q70 := Arr (Tilt.Col t) q33
                                          let q79 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q28 Transfer.Prog.empty (Tilt.Col t)
                                          have q88 := fun (q50 : ShelfModel.Stage) => have q86 := (fun (q51 : ShelfModel.Sample → Type) (q52 : Rep q50 (Tilt.Col t) q51) => have q85 := (fun (q53 : Reidx q50)
                                            (q54 : (i : ShelfModel.Sample) → q51 (q53.run i)) (q55 : Rep q53.stage j q54) => have q83 := (fun (q56 : ShelfModel.Sample → Type) (q57 : Rep q53.stage (Tilt.Row t) q56) => have q82 := (fun
                                            (q58 : Reidx q53.stage) (q59 : (i : ShelfModel.Sample) → q56 (q58.run i)) (q60 : Rep q58.stage i q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (Tilt.Col t) _ (fun i => q51
                                            (q53.run (q58.run i))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx q52 q53) q58) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (Tilt.Row t) _ (fun i => q56
                                            (q58.run i)) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q57 q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ Coin _ (fun i => Bool) q62
                                            (@Transfer.tr_std q58.stage Type Bool) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q33 _
                                            (fun i => q56 (q58.run i) → Bool) q61 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q81 := (fun (q67 : Reidx q58.stage)
                                            (q68 : (i : ShelfModel.Sample) → q51 (q53.run (q58.run (q67.run i))) → q56 (q58.run (q67.run i)) → Bool) (q69 : Rep q67.stage A q68) => have q71 := (Rep.reidx (Rep.reidx
                                            (Rep.reidx q52 q53) q58) q67 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (Tilt.Col t) _ (fun i => q51 (q53.run (q58.run (q67.run i))))
                                            (@Transfer.Prog.models_empty q67.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (Tilt.Row t) _ (fun i => q56 (q58.run (q67.run i))) q72 (Rep.reidx
                                            (Rep.reidx q57 q58) q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Col t) _ j _ (fun i => q54 (q58.run (q67.run i))) q73 (Rep.reidx (Rep.reidx q55 q58) q67) :);
                                            have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Row t) _ i _ (fun i => q59 (q67.run i)) q74 (Rep.reidx q60 q67) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                                            ρ.1.1.1.2 → ρ.1.1.2 → Bool) q70 _ A _ q68 q75 q69 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q33 _ (fun i => q56 (q58.run (q67.run i)) → Bool) q72
                                            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q28 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q28 _ _ _ _ (@Transfer.Prog.models_empty q67.stage) (Rep.reidx
                                            (Rep.reidx q57 q58) q67)) (@Transfer.tr_std _ Type Bool))) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q80 := (@Transfer.Prog.fits q67.stage
                                            ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2 → Bool)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Bool) (fun ρ k l =>
                                            if k = ρ.1.1.2 ∧ l = ρ.1.2 then !ρ.2 k l else ρ.2 k l) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) q70
                                            (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Tilt.Row t) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Tilt.Col t)
                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q28 q79 (Tilt.Row t)) j) i) A) q70 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q51 (q53.run (q58.run (q67.run i)))⟩, q56 (q58.run (q67.run i))⟩, q54
                                            (q58.run (q67.run i))⟩, q59 (q67.run i)⟩, q68 i⟩) q76 q78 :); (Transfer.doneBase q67.stage _ q80 :) :); (Transfer.discharge _ _ q70 _ _ q66 q81 :) :); (Transfer.discharge _ _ _ _ _ q57 q82 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage (Type 1) Type) q83 :) :); (Transfer.discharge _ _ _ _ _ q52 q85 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 1) Type) q86 :)
                                          have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                            (@Transfer.tr_std q1 ℕ _)) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q4 :);
                                            have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q108 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q8.run i)))
                                            (q10 : Rep q8.stage k q9) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q8)) :); have q12 := (Transfer.Prog.models_push _
                                            (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :);
                                            have q107 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q8.run (q14.run i)))) (q16 : Rep q14.stage j q15) => have q17 := (Transfer.tr_not _ _
                                            (@Transfer.tr_eq _ _ _ k j _ q15 (@Rep.reidx _ _ _ k q9 q10 q14) q16) :); have q106 := (fun (q18 : Reidx q14.stage) (q19 : ∀ (i : ShelfModel.Sample), ¬q9 (q14.run (q18.run i)) = q15
                                            (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q8.run (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                                            (Rep.reidx (Rep.reidx q3 q8) q14) q18) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q105 := (fun (q22 : Reidx q18.stage) (q23 : (i : ShelfModel.Sample) → Fin
                                            (q2 (q8.run (q14.run (q18.run (q22.run i)))))) (q24 : Rep q22.stage i q23) => have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
                                            (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                            (Rep.reidx (Rep.reidx q3 q8) q14) q18) q22)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q22.run i)))))
                                            (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _
                                            (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q22.run i)))))) (@Transfer.Prog.models_empty q22.stage) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Type) q28 _ (Tilt.Row t) _ (fun i => Fin (q2 (q8.run (q14.run (q18.run (q22.run i)))))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                            (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q18) q22))) :); have q31 := (Transfer.Prog.models_push _
                                            (fun ρ => Type) q28 _ Coin _ (fun i => Bool) q30 (@Transfer.tr_std q22.stage Type Bool) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :);
                                            have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q33 _ (fun i => Fin (q2 (q8.run (q14.run (q18.run (q22.run i))))) → Bool) q29 q32 :); have q35 := (Transfer.Prog.rep_readType _
                                            (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q104 := (fun (q36 : Reidx q22.stage) (q37 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q22.run (q36.run i)))))) → Fin (q2
                                            (q8.run (q14.run (q18.run (q22.run (q36.run i)))))) → Bool) (q38 : Rep q36.stage A q37) => have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
                                            (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q36.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _
                                            (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q18) q22) q36)) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 (q8.run
                                            (q14.run (q18.run (q22.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :);
                                            have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q22.run (q36.run i)))))))
                                            (@Transfer.Prog.models_empty q36.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q8.run (q14.run (q18.run (q22.run (q36.run i))))))
                                            (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q18) q22) q36) :); have q45 := (Transfer.Prog.rep_readType _
                                            (fun ρ => Fin ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (Tilt.Row t) _ (fun i => Fin (q2 (q8.run (q14.run (q18.run (q22.run (q36.run i)))))))
                                            (@Transfer.Prog.models_empty q36.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ Coin _ (fun i => Bool) q46 (@Transfer.tr_std q36.stage Type Bool) :);
                                            have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q33 _ (fun i => Fin (q2 (q8.run (q14.run (q18.run
                                            (q22.run (q36.run i)))))) → Bool) q43 q48 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (Tilt.Row t) _ (fun i => Fin (q2 (q8.run (q14.run (q18.run (q22.run
                                            (q36.run i))))))) q43 q45 :); have q90 := (Rep.reidx (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q15 q16 q18) q22) q36 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
                                            (Tilt.Col t) _ j _ (fun i => q15 (q18.run (q22.run (q36.run i)))) q89 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Row t) _ i _ (fun i => q23 (q36.run i)) q91
                                            (@Rep.reidx _ _ _ i q23 q24 q36) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) q70 _ A _ q37 q92 q38 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (Transfer.doneClose _ _ q88) _ q93 :); have q95 := (@Transfer.Prog.models_push q36.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q70 (Transfer.Prog.push
                                            ((_ : PUnit.{1}) × Type) (fun ρ => Type) q28 q79 q33) (toggle i j A) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q22.run (q36.run i))))))⟩, Fin (q2 (q8.run (q14.run
                                            (q18.run (q22.run (q36.run i)))))) → Bool⟩) (fun (x70 : ShelfModel.Sample) => fun (x71 : Fin (Nat.cast 2 * q2 (q8.run (q14.run (q18.run (q22.run (q36.run x70))))))) => fun (l : Fin (q2 (q8.run
                                            (q14.run (q18.run (q22.run (q36.run x70))))))) => @ite Bool (x71 = q15 (q18.run (q22.run (q36.run x70))) ∧ l = q23 (q36.run x70)) (@instDecidableAnd (x71 = q15 (q18.run (q22.run (q36.run x70))))
                                            (l = q23 (q36.run x70)) (propDecidable (x71 = q15 (q18.run (q22.run (q36.run x70))))) (propDecidable (l = q23 (q36.run x70)))) (!q37 x70 x71 l) (q37 x70 x71 l)) q49 q94 :); have q96 := (Rep.reidx
                                            (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k q9 q10 q14) q18) q22) q36 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tilt.Col t) _ k _ (fun i => q9 (q14.run
                                            (q18.run (q22.run (q36.run i))))) q95 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tilt.Col t) q33 A k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _
                                            (@Transfer.Prog.models_push _ _ _ q70 _ A _ q37 q49 q38) q96) :); have q99 := (Transfer.tr_eq _ _ (ieval (toggle i j A) k) (ieval A k) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q97) q98 :);
                                            have q102 := (fun (q100 : ShelfModel.Sample) => q0 _ _ _ (q19 (q22.run (q36.run q100))) (q23 (q36.run q100)) (q37 q100) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q99 q102) :) :);
                                            (Transfer.discharge _ _ (Tilt.Mat t) _ _ q35 q104 :) :); (Transfer.discharge _ _ (Tilt.Row t) _ _ q21 q105 :) :); (Transfer.dischargeProof _ _ _ h _ q17 q106 :) :); (Transfer.discharge _ _
                                            (Tilt.Col t) _ _ q13 q107 :) :); (Transfer.discharge _ _ (Tilt.Col t) _ _ q7 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q109 :)
                                          exact Transfer.doneClose _ _ q111); clear i j A k h; intro capture k j h i A); simp [h]
  rw [col,col,e]

theorem eval_col (A : t.Mat) (j : t.Col) (i : t.Row) (x : V.El ⊤) :
    (col V A j x).eval i = if A j i = std true then x else 0 := by
  rw [col,Hom.eval_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J)
    (hf := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto Coin J)) (Plot.app (legal_ieval_const (ieval A j) J) ‹Plot x›)) (legal_auto (std true) J)) (legal_auto
                (Hom.id V) J) (legal_auto 0 J))]; split_ifs <;> simp

theorem toggle_span (i : t.Row) (j : t.Col) (A : t.Mat) (U : V.Sub) :
    (inj V i).image U ≤ (col V A j).image U ⊔ (col V (toggle i j A) j).image U := by
  rw [Hom.image_le_iff]
  intro x hx
  let a := col V A j x
  let b := col V (toggle i j A) j x
  let W := (col V A j).image U ⊔ (col V (toggle i j A) j).image U
  have ha : a ∈ₕ W := (show _ ≤ W from le_sup_left) (Hom.mem_image_of_mem _ hx)
  have hb : b ∈ₕ W := (show _ ≤ W from le_sup_right) (Hom.mem_image_of_mem _ hx)
  have e : inj V i x = (if A j i = std true then a - b else b - a) := by
    ext k
    unfold a b
    rw [inj, Hom.eval_single, apply_ite (fun z => El.eval z k)]
    simp only [El.eval_sub,eval_col]
    by_cases h : k = i
    · subst k
      have f : toggle i j A j i = std true ↔ A j i ≠ std true := by (suffices q0 : ∀ (capture : ℕ), ∀ (x18 : Fin (Nat.cast (nat_lit 2) * capture)), ∀ (x19 : Fin capture), ∀ (x20 : Fin (Nat.cast
                                                                       (nat_lit 2) * capture) → Fin capture → Bool), @Iff (@Eq Bool ((fun (k : Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat
                                                                       (nat_lit 2)) capture)) (l : Fin capture) => @ite Bool (And (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat
                                                                       (nat_lit 2)) capture)) k x18) (@Eq (Fin capture) l x19)) (@instDecidableAnd (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat
                                                                       (nat_lit 2)) capture)) k x18) (@Eq (Fin capture) l x19) (propDecidable (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat
                                                                       (nat_lit 2)) capture)) k x18)) (propDecidable (@Eq (Fin capture) l x19))) (not (x20 k l)) (x20 k l)) x18 x19) true) (¬x20 x18 x19 = true) from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q16 := GermKit.U.standard Type
                                                                        let q23 := Arr (Tilt.Row t) Coin
                                                                        let q29 := ieval (toggle i j A) j
                                                                        have q32 := @ieval._proof_1 (Tilt.Col t) q23 (toggle i j A) j
                                                                        let q58 := Arr (Tilt.Col t) q23
                                                                        have q75 := fun (q38 : ShelfModel.Stage) => have q73 := (fun (q39 : ShelfModel.Sample → Type) (q40 : Rep q38 (Tilt.Col t) q39) => have q72 := (fun (q41 : Reidx q38)
                                                                          (q42 : (i : ShelfModel.Sample) → q39 (q41.run i)) (q43 : Rep q41.stage j q42) => have q70 := (fun (q44 : ShelfModel.Sample → Type) (q45 : Rep q41.stage
                                                                          (Tilt.Row t) q44) => have q69 := (fun (q46 : Reidx q41.stage) (q47 : (i : ShelfModel.Sample) → q44 (q46.run i)) (q48 : Rep q46.stage i q47) =>
                                                                          have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Col t) _ (fun i => q39 (q41.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx
                                                                          (Rep.reidx q40 q41) q46) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Row t) _ (fun i => q44 (q46.run i))
                                                                          (@Transfer.Prog.models_empty q46.stage) (Rep.reidx q45 q46) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ Coin _ (fun i => Bool) q50
                                                                          (@Transfer.tr_std q46.stage Type Bool) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Type) q16 _ q23 _ (fun i => q44 (q46.run i) → Bool) q49 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :);
                                                                          have q68 := (fun (q55 : Reidx q46.stage) (q56 : (i : ShelfModel.Sample) → q39 (q41.run (q46.run (q55.run i))) → q44 (q46.run (q55.run i)) → Bool)
                                                                          (q57 : Rep q55.stage A q56) => have q59 := (Rep.reidx (Rep.reidx (Rep.reidx q40 q41) q46) q55 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _
                                                                          (Tilt.Col t) _ (fun i => q39 (q41.run (q46.run (q55.run i)))) (@Transfer.Prog.models_empty q55.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type) q16 _ (Tilt.Row t) _ (fun i => q44 (q46.run (q55.run i))) q60 (Rep.reidx (Rep.reidx q45 q46) q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
                                                                          (Tilt.Col t) _ j _ (fun i => q42 (q46.run (q55.run i))) q61 (Rep.reidx (Rep.reidx q43 q46) q55) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
                                                                          (Tilt.Row t) _ i _ (fun i => q47 (q55.run i)) q62 (Rep.reidx q48 q55) :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          ρ.1.1.1.2 → ρ.1.1.2 → Bool) q58 _ A _ q56 q63 q57 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q23 _ (fun i => q44 (q46.run
                                                                          (q55.run i)) → Bool) q60 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q16 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q16 _ _ _ _
                                                                          (@Transfer.Prog.models_empty q55.stage) (Rep.reidx (Rep.reidx q45 q46) q55)) (@Transfer.tr_std _ Type Bool))) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                          ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (@Transfer.Prog.fits q55.stage
                                                                          ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2 → Bool)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Bool) (fun ρ k l =>
                                                                          if k = ρ.1.1.2 ∧ l = ρ.1.2 then !ρ.2 k l else ρ.2 k l) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                                                                          ρ.1.1.1.2 → ρ.1.1.2 → Bool) q58 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Tilt.Row t) (Transfer.Prog.push
                                                                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Tilt.Col t) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16
                                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty (Tilt.Col t)) (Tilt.Row t)) j) i) A) q58 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q39 (q41.run (q46.run
                                                                          (q55.run i)))⟩, q44 (q46.run (q55.run i))⟩, q42 (q46.run (q55.run i))⟩, q47 (q55.run i)⟩, q56 i⟩) q64 q66 :); (Transfer.doneBase q55.stage _ q67 :) :);
                                                                          (Transfer.discharge _ _ q58 _ _ q54 q68 :) :); (Transfer.discharge _ _ _ _ _ q45 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41.stage
                                                                          (Type 1) Type) q70 :) :); (Transfer.discharge _ _ _ _ _ q40 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) Type) q73 :)
                                                                        have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                          (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i =>
                                                                          Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q4 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q100 := (fun (q7 : Reidx q1)
                                                                          (q8 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q7.run i))) (q9 : Rep q7.stage j q8) => have q98 := (fun (q10 : Reidx q7.stage)
                                                                          (q11 : (i : ShelfModel.Sample) → Fin (q2 (q7.run (q10.run i)))) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                          (@Transfer.Prog.models_empty q10.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q7) q10)) :);
                                                                          have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q2 (q7.run (q10.run i)))
                                                                          (@Transfer.Prog.models_empty q10.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _
                                                                          (fun ρ => Type) q16 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q7.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q15 :);
                                                                          have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx
                                                                          (Rep.reidx q3 q7) q10) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _
                                                                          (Tilt.Row t) _ (fun i => Fin (q2 (q7.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type) q16 _ Coin _ (fun i => Bool) q20 (@Transfer.tr_std q10.stage Type Bool) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
                                                                          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q23 _ (fun i => Fin (q2 (q7.run (q10.run i))) → Bool) q17 q22 :);
                                                                          have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q97 := (fun (q26 : Reidx q10.stage) (q27 : (i : ShelfModel.Sample) → Fin
                                                                          (Nat.cast 2 * q2 (q7.run (q10.run (q26.run i)))) → Fin (q2 (q7.run (q10.run (q26.run i)))) → Bool) (q28 : Rep q26.stage A q27) =>
                                                                          have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Row t) _ (fun i => Fin (q2 (q7.run (q10.run (q26.run i)))))
                                                                          (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                          (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q26))) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type) q16 _ Coin _ (fun i => Bool) q30 (@Transfer.tr_std q26.stage Type Bool) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2
                                                                          (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26.stage)
                                                                          (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q26)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                          (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q2 (q7.run (q10.run (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) q33 :); have q35 := (Transfer.Prog.rep_readType _
                                                                          (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q7.run (q10.run
                                                                          (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ q23 _ (fun i => Fin (q2 (q7.run
                                                                          (q10.run (q26.run i)))) → Bool) q36 (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q16 _ (Tilt.Row t) _
                                                                          (fun i => Fin (q2 (q7.run (q10.run (q26.run i))))) q36 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                          (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q7) q10) q26))) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2)
                                                                          (Tilt.Col t) _ j _ (fun i => q8 (q10.run (q26.run i))) q76 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q8 q9 q10) q26) :); have q78 := (Transfer.Prog.models_push _
                                                                          (fun ρ => ρ.1.2) (Tilt.Row t) _ i _ (fun i => q11 (q26.run i)) q77 (Rep.reidx q12 q26) :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          ρ.1.1.1.2 → ρ.1.1.2 → Bool) q58 _ A _ q27 q78 q28 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ q79 :);
                                                                          have q81 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q58 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                          (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty (Tilt.Col t)) q23) (toggle i j A) (fun i => ⟨⟨PUnit.unit, Fin
                                                                          (Nat.cast 2 * q2 (q7.run (q10.run (q26.run i))))⟩, Fin (q2 (q7.run (q10.run (q26.run i)))) → Bool⟩) (fun (x62 : ShelfModel.Sample) => fun (k : Fin (Nat.cast 2 * q2
                                                                          (q7.run (q10.run (q26.run x62))))) => fun (l : Fin (q2 (q7.run (q10.run (q26.run x62))))) => @ite Bool (k = q8 (q10.run (q26.run x62)) ∧ l = q11 (q26.run x62))
                                                                          (@instDecidableAnd (k = q8 (q10.run (q26.run x62))) (l = q11 (q26.run x62)) (propDecidable (k = q8 (q10.run (q26.run x62)))) (propDecidable (l = q11 (q26.run x62))))
                                                                          (!q27 x62 k l) (q27 x62 k l)) q37 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tilt.Col t) _ j _ (fun i => q8 (q10.run (q26.run i))) q81
                                                                          (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q8 q9 q10) q26) :); have q83 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                          ρ.1.2 → ρ.2) q23 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty
                                                                          (Tilt.Row t)) Coin) q29 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q7.run (q10.run (q26.run i))))⟩, Bool⟩) (fun (x64 : ShelfModel.Sample) => fun (l : Fin (q2 (q7.run (q10.run
                                                                          (q26.run x64))))) => @ite Bool (q8 (q10.run (q26.run x64)) = q8 (q10.run (q26.run x64)) ∧ l = q11 (q26.run x64)) (@instDecidableAnd (q8 (q10.run (q26.run x64)) = q8
                                                                          (q10.run (q26.run x64))) (l = q11 (q26.run x64)) (propDecidable (q8 (q10.run (q26.run x64)) = q8 (q10.run (q26.run x64)))) (propDecidable (l = q11 (q26.run x64))))
                                                                          (!q27 x64 (q8 (q10.run (q26.run x64))) l) (q27 x64 (q8 (q10.run (q26.run x64))) l)) q31 (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q82) :);
                                                                          have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tilt.Row t) _ i _ (fun i => q11 (q26.run i)) q83 (Rep.reidx q12 q26) :);
                                                                          have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tilt.Row t) Coin q29 i) _ q84 :); have q86 := (Transfer.tr_eq _ _ (ieval q29 i) _ _ _ q85
                                                                          (@Transfer.tr_std q26.stage Bool true) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tilt.Col t) q23 A j) _
                                                                          (@Transfer.Prog.models_push _ _ _ _ _ j _ _ (@Transfer.Prog.models_push _ _ _ q58 _ A _ q27 q37 q28) (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q8 q9 q10) q26)) :);
                                                                          have q88 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q23 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                          (fun ρ => Type) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q16 Transfer.Prog.empty (Tilt.Row t)) Coin) (ieval A j) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q7.run
                                                                          (q10.run (q26.run i))))⟩, Bool⟩) (fun i => q27 i (q8 (q10.run (q26.run i)))) q31 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                          (Tilt.Row t) _ i _ (fun i => q11 (q26.run i)) q88 (Rep.reidx q12 q26) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tilt.Row t) Coin
                                                                          (ieval A j) i) _ q89 :); have q91 := (Transfer.tr_eq _ _ (ieval (ieval A j) i) _ _ _ q90 (@Transfer.tr_std q26.stage Bool true) :);
                                                                          have q92 := (Transfer.tr_iff _ _ _ _ q86 (Transfer.tr_not _ _ q91) :); have q95 := (fun (q93 : ShelfModel.Sample) => q0 (q2 (q7.run (q10.run (q26.run q93)))) (q8
                                                                          (q10.run (q26.run q93))) (q11 (q26.run q93)) (q27 q93) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q92 q95) :) :); (Transfer.discharge _ _
                                                                          (Tilt.Mat t) _ _ q25 q97 :) :); (Transfer.discharge _ _ (Tilt.Row t) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q7))) q98 :) :); (Transfer.discharge _ _ (Tilt.Col t) _ _ q6 q100 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q101 :)
                                                                        exact Transfer.doneClose _ _ q103); clear i j A a b W ha hb; intro capture j i A); simp
      simp [f]; split_ifs <;> simp_all
    · have f : toggle i j A j k = A j k := by (suffices q0 : ∀ (capture : ℕ), ∀ (x20 : Fin capture), ∀ (x21 : Fin capture), (¬x20 = x21) → ∀ (x23 : Fin (Nat.cast (nat_lit 2) * capture)), ∀ (x24 : Fin (Nat.cast
                                                 (nat_lit 2) * capture) → Fin capture → Bool), @Eq Bool ((fun (k : Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture))
                                                 (l : Fin capture) => @ite Bool (And (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x23) (@Eq (Fin capture) l x21))
                                                 (@instDecidableAnd (@Eq (Fin (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x23) (@Eq (Fin capture) l x21) (propDecidable (@Eq (Fin
                                                 (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@Nat.cast Nat instNatCastNat (nat_lit 2)) capture)) k x23)) (propDecidable (@Eq (Fin capture) l x21))) (not (x24 k l)) (x24 k l)) x23 x20)
                                                 (x24 x23 x20) from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  let q24 := GermKit.U.standard Type
                                                  let q29 := Arr (Tilt.Row t) Coin
                                                  let q35 := ieval (toggle i j A) j
                                                  have q40 := @ieval._proof_1 (Tilt.Col t) q29 (toggle i j A) j
                                                  let q66 := Arr (Tilt.Col t) q29
                                                  let q75 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q24 Transfer.Prog.empty (Tilt.Col t)
                                                  have q84 := fun (q46 : ShelfModel.Stage) => have q82 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q46 (Tilt.Col t) q47) => have q81 := (fun (q49 : Reidx q46)
                                                    (q50 : (i : ShelfModel.Sample) → q47 (q49.run i)) (q51 : Rep q49.stage j q50) => have q79 := (fun (q52 : ShelfModel.Sample → Type) (q53 : Rep q49.stage (Tilt.Row t) q52) =>
                                                    have q78 := (fun (q54 : Reidx q49.stage) (q55 : (i : ShelfModel.Sample) → q52 (q54.run i)) (q56 : Rep q54.stage i q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _
                                                    (Tilt.Col t) _ (fun i => q47 (q49.run (q54.run i))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx q48 q49) q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) q24 _ (Tilt.Row t) _ (fun i => q52 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q53 q54) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ Coin _
                                                    (fun i => Bool) q58 (@Transfer.tr_std q54.stage Type Bool) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) q24 _ q29 _ (fun i => q52 (q54.run i) → Bool) q57 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q77 := (fun
                                                    (q63 : Reidx q54.stage) (q64 : (i : ShelfModel.Sample) → q47 (q49.run (q54.run (q63.run i))) → q52 (q54.run (q63.run i)) → Bool) (q65 : Rep q63.stage A q64) => have q67 := (Rep.reidx
                                                    (Rep.reidx (Rep.reidx q48 q49) q54) q63 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ (Tilt.Col t) _ (fun i => q47 (q49.run (q54.run (q63.run i))))
                                                    (@Transfer.Prog.models_empty q63.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ (Tilt.Row t) _ (fun i => q52 (q54.run (q63.run i))) q68 (Rep.reidx
                                                    (Rep.reidx q53 q54) q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Col t) _ j _ (fun i => q50 (q54.run (q63.run i))) q69 (Rep.reidx (Rep.reidx q51 q54) q63) :);
                                                    have q71 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Row t) _ i _ (fun i => q55 (q63.run i)) q70 (Rep.reidx q56 q63) :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    ρ.1.1.1.2 → ρ.1.1.2 → Bool) q66 _ A _ q64 q71 q65 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q29 _ (fun i => q52 (q54.run (q63.run i)) → Bool) q68
                                                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q24 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q24 _ _ _ _ (@Transfer.Prog.models_empty q63.stage)
                                                    (Rep.reidx (Rep.reidx q53 q54) q63)) (@Transfer.tr_std _ Type Bool))) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :);
                                                    have q76 := (@Transfer.Prog.fits q63.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) × (ρ.1.1.1.2 → ρ.1.1.2 → Bool)) (fun ρ => ρ.1.1.1.1.2 → ρ.1.1.1.2 → Bool)
                                                    (fun ρ k l => if k = ρ.1.1.2 ∧ l = ρ.1.2 then !ρ.2 k l else ρ.2 k l) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                                                    ρ.1.1.1.2 → ρ.1.1.2 → Bool) q66 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Tilt.Row t) (Transfer.Prog.push
                                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Tilt.Col t) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q24 q75 (Tilt.Row t)) j) i) A) q66 (fun i =>
                                                    ⟨⟨⟨⟨⟨PUnit.unit, q47 (q49.run (q54.run (q63.run i)))⟩, q52 (q54.run (q63.run i))⟩, q50 (q54.run (q63.run i))⟩, q55 (q63.run i)⟩, q64 i⟩) q72 q74 :);
                                                    (Transfer.doneBase q63.stage _ q76 :) :); (Transfer.discharge _ _ q66 _ _ q62 q77 :) :); (Transfer.discharge _ _ _ _ _ q53 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                    (@Transfer.tr_std q49.stage (Type 1) Type) q79 :) :); (Transfer.discharge _ _ _ _ _ q48 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 (Type 1) Type) q82 :)
                                                  let q93 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q24 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q24 Transfer.Prog.empty (Tilt.Row t)) Coin
                                                  have q115 := fun (q1 : ShelfModel.Stage) => have q113 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q111 := (fun (q4 : Reidx q1)
                                                    (q5 : (i : ShelfModel.Sample) → Fin (q2 (q4.run i))) (q6 : Rep q4.stage k q5) => have q109 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Fin (q2 (q4.run (q7.run i))))
                                                    (q9 : Rep q7.stage i q8) => have q10 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q6 q7) q9) :); have q108 := (fun (q11 : Reidx q7.stage)
                                                    (q12 : ∀ (i : ShelfModel.Sample), ¬q5 (q7.run (q11.run i)) = q8 (q11.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
                                                    (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage ℕ (Nat.cast 2)) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q4.run
                                                    (q7.run (q11.run i)))) q13 (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ q14 :);
                                                    have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q2 (q4.run (q7.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q15 :);
                                                    have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q107 := (fun (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q4.run (q7.run
                                                    (q11.run (q18.run i)))))) (q20 : Rep q18.stage j q19) => have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
                                                    (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _
                                                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) q18)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q2 (q4.run (q7.run
                                                    (q11.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q25 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) q24 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q4.run (q7.run (q11.run (q18.run i)))))) (@Transfer.Prog.models_empty q18.stage) q23 :);
                                                    have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ (Tilt.Row t) _ (fun i => Fin (q2 (q4.run (q7.run (q11.run (q18.run i)))))) (@Transfer.Prog.models_empty q18.stage)
                                                    (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
                                                    (Rep.reidx q3 q4) q7) q11) q18))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ Coin _ (fun i => Bool) q26 (@Transfer.tr_std q18.stage Type Bool) :);
                                                    have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q29 _ (fun i => Fin (q2 (q4.run (q7.run (q11.run
                                                    (q18.run i))))) → Bool) q25 q28 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q106 := (fun (q32 : Reidx q18.stage)
                                                    (q33 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q4.run (q7.run (q11.run (q18.run (q32.run i)))))) → Fin (q2 (q4.run (q7.run (q11.run (q18.run (q32.run i)))))) → Bool)
                                                    (q34 : Rep q32.stage A q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Tilt.m t) _ (fun i => q2 (q4.run (q7.run (q11.run (q18.run (q32.run i))))))
                                                    (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q11) q18) q32) :); have q37 := (Transfer.Prog.rep_readType _
                                                    (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ (Tilt.Row t) _ (fun i => Fin (q2 (q4.run (q7.run (q11.run (q18.run (q32.run i)))))))
                                                    (@Transfer.Prog.models_empty q32.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ Coin _ (fun i => Bool) q38 (@Transfer.tr_std q32.stage Type Bool) :);
                                                    have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                                                    (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
                                                    (Rep.reidx q3 q4) q7) q11) q18) q32)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q2 (q4.run (q7.run (q11.run (q18.run
                                                    (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type) q24 _ (Tilt.Col t) _ (fun i => Fin (Nat.cast 2 * q2 (q4.run (q7.run (q11.run (q18.run (q32.run i))))))) (@Transfer.Prog.models_empty q32.stage) q43 :);
                                                    have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ q29 _ (fun i => Fin (q2 (q4.run (q7.run (q11.run (q18.run (q32.run i)))))) → Bool) q44
                                                    (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q24 _ (Tilt.Row t) _ (fun i => Fin (q2 (q4.run (q7.run (q11.run (q18.run
                                                    (q32.run i))))))) q44 q37 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Col t) _ j _ (fun i => q19 (q32.run i)) q85 (Rep.reidx q20 q32) :); have q87 := (Rep.reidx
                                                    (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q8 q9 q11) q18) q32 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Tilt.Row t) _ i _ (fun i => q8 (q11.run (q18.run
                                                    (q32.run i)))) q86 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2 → Bool) q66 _ A _ q33 q88 q34 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (Transfer.doneClose _ _ q84) _ q89 :); have q91 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q66 (Transfer.Prog.push
                                                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) q24 q75 q29) (toggle i j A) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q2 (q4.run (q7.run (q11.run (q18.run (q32.run i))))))⟩, Fin (q2 (q4.run
                                                    (q7.run (q11.run (q18.run (q32.run i)))))) → Bool⟩) (fun (x74 : ShelfModel.Sample) => fun (x75 : Fin (Nat.cast 2 * q2 (q4.run (q7.run (q11.run (q18.run (q32.run x74))))))) => fun (l : Fin
                                                    (q2 (q4.run (q7.run (q11.run (q18.run (q32.run x74))))))) => @ite Bool (x75 = q19 (q32.run x74) ∧ l = q8 (q11.run (q18.run (q32.run x74)))) (@instDecidableAnd (x75 = q19 (q32.run x74))
                                                    (l = q8 (q11.run (q18.run (q32.run x74)))) (propDecidable (x75 = q19 (q32.run x74))) (propDecidable (l = q8 (q11.run (q18.run (q32.run x74)))))) (!q33 x74 x75 l)
                                                    (q33 x74 x75 l)) q45 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tilt.Col t) _ j _ (fun i => q19 (q32.run i)) q91 (Rep.reidx q20 q32) :);
                                                    have q94 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q29 q93 q35 (fun i => ⟨⟨PUnit.unit, Fin (q2 (q4.run (q7.run (q11.run (q18.run
                                                    (q32.run i))))))⟩, Bool⟩) (fun (x77 : ShelfModel.Sample) => fun (l : Fin (q2 (q4.run (q7.run (q11.run (q18.run (q32.run x77))))))) => @ite Bool (q19 (q32.run x77) = q19
                                                    (q32.run x77) ∧ l = q8 (q11.run (q18.run (q32.run x77)))) (@instDecidableAnd (q19 (q32.run x77) = q19 (q32.run x77)) (l = q8 (q11.run (q18.run (q32.run x77)))) (propDecidable (q19
                                                    (q32.run x77) = q19 (q32.run x77))) (propDecidable (l = q8 (q11.run (q18.run (q32.run x77)))))) (!q33 x77 (q19 (q32.run x77)) l) (q33 x77 (q19 (q32.run x77)) l)) q39
                                                    (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q92) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tilt.Row t) _ k _ (fun i => q5 (q7.run (q11.run (q18.run (q32.run i))))) q94
                                                    (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _ (Rep.reidx q6 q7) q11) q18) q32) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1
                                                    (Tilt.Row t) Coin q35 k) _ q95 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tilt.Col t) q29 A j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _
                                                    (@Transfer.Prog.models_push _ _ _ q66 _ A _ q33 q45 q34) (Rep.reidx q20 q32)) :); have q98 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                    ρ.1.2 → ρ.2) q29 q93 (ieval A j) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q4.run (q7.run (q11.run (q18.run (q32.run i))))))⟩, Bool⟩) (fun i => q33 i (q19 (q32.run i))) q39 q97 :);
                                                    have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Tilt.Row t) _ k _ (fun i => q5 (q7.run (q11.run (q18.run (q32.run i))))) q98 (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _
                                                    (@Rep.reidx _ _ _ k _ (Rep.reidx q6 q7) q11) q18) q32) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Tilt.Row t) Coin (ieval A j) k) _ q99 :);
                                                    have q101 := (Transfer.tr_eq _ _ (ieval q35 k) (ieval (ieval A j) k) _ _ q96 q100 :); have q104 := (fun (q102 : ShelfModel.Sample) => q0 _ _ _ (q12 (q18.run (q32.run q102))) (q19
                                                    (q32.run q102)) (q33 q102) :); (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q101 q104) :) :); (Transfer.discharge _ _ (Tilt.Mat t) _ _ q31 q106 :) :); (Transfer.discharge _ _
                                                    (Tilt.Col t) _ _ q17 q107 :) :); (Transfer.dischargeProof _ _ _ h _ q10 q108 :) :); (Transfer.discharge _ _ (Tilt.Row t) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q109 :) :); (Transfer.discharge _ _ (Tilt.Row t) _ _
                                                    (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q111 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q113 :)
                                                  exact Transfer.doneClose _ _ q115); clear i j A a b W ha hb k h; intro capture k i h j A); simp [h]
      simp [h,f]
  rw [e]
  split_ifs
  · exact W.sub_mem ha hb
  · exact W.sub_mem hb ha

def fold (V : C.Obj) (A : t.Mat) : t.Deck V ⟶ₕ t.Goal V := Hom.copi (col V A)
theorem legal_fold : Legal (fold (C := C) (t := t)) := by unfold fold; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_copi J_1) (legal_auto (Tilt.Col t) J_1))
                                                            (plot_proof fun i => Tilt.instSmallCol t)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_1) (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_pi J_1) (legal_auto
                                                            (Tilt.Row t) J_1)) (plot_proof fun i => κ.arity)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (legal_wire J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
                                                            (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Plot.app (Plot.app (Plot.app (legal_piNum J_1) (legal_auto (Tilt.Row t) J_1)) (plot_proof fun i => Tilt.instSmallRow t))
                                                            (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app
                                                            (Plot.app (Plot.app (Zone.legal_pi J_1) (legal_auto (Tilt.Row t) J_1)) (plot_proof fun i => Tilt.instSmallRow t)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (legal_wire J_2) (Plot.app
                                                            (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (plot_fun fun J_2 r_1 x_2 a => Plot.app (legal_den J_2)
                                                            (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (plot_proof fun i => pi._proof_2 fun x_2 => x
                                                            (ieval r i)))) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))
                                                            (Plot.app (Plot.app (legal_col J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)

/-- Image on first n columns. -/
def fan (A : t.Mat) (T : t.Col → V.Sub) (n : ℕˢ) :=
  ⋁ₕ j, if hval j < n then (col V A j).image (T j) else ⊥

theorem legal_fan : Legal (fan (V := V) (t := t)) := by unfold fan; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_join J_2) (legal_auto
                                                          (HFin (2 * Tilt.m t)) J_2)) (plot_proof fun i => Tilt.instSmallCol t)) (legal_auto (Tilt.Goal t V) J_2)) (plot_fun fun J_3 r_2 x_3 a => plot_ite (Transfer.Prog.plot_readProp
  ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
  (2 * Tilt.m t)) J_3) ‹Plot x_3›))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (legal_auto V J_3)) (legal_auto
  (Tilt.Goal t V) J_3)) (Plot.app (Plot.app (Plot.app (legal_col J_3) (legal_auto V J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)) (legal_auto ⊥ J_3))

variable (A : t.Mat) {T : t.Col → V.Sub} (lT : Legal T)

theorem fan_part (j : t.Col) {n} (h : hval j < n) : (col V A j).image (T j) ≤ fan A T n := by
  unfold fan
  apply le_trans _ (Sub.le_join _ j)
  rw [if_pos h]

theorem fan_early (n) (S : t.Col → V.Sub) (h : ∀ j, hval j < n → T j = S j) :
    fan A T n = fan A S n := by
  unfold fan
  congr 1; funext k
  split_ifs with hk
  · rw [h k hk]
  · rfl

include lT

theorem fan_last : fan A T (2*t.m) = (fold V A).image (Sub.pi T) := by
  rw [fold,Hom.image_copi_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto V J) (hf := by exact fun I => Plot.app (Plot.app (legal_col I) (legal_auto V I)) (legal_auto A I)) (hU := by exact fun I => lT I),fan]
  congr 1; funext j
  rw [if_pos (by (suffices q0 : ∀ (capture : ℕ) (j : Fin (Nat.cast (nat_lit 2) * capture)), j.val < Nat.cast (nat_lit 2) * capture from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q5 := 2 * Tilt.m t
                     have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
                       (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q6 := (Transfer.Prog.models_push _
                       (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q4 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q23 := (fun (q8 : Reidx q1)
                       (q9 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q8.run i))) (q10 : Rep q8.stage j q9) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
                       (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q8)) :);
                       have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                       (HFin q5) _ j _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q5 j) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q9 i).val)
                       (@Transfer.Prog.models_empty q8.stage) q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _
                       (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q8)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i =>
                       Nat.cast 2 * q2 (q8.run i)) q15 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :); have q21 := (fun (q20 : ShelfModel.Sample) => q0 (q2 (q8.run q20)) (q9 q20) :);
                       (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q19 q21) :) :); (Transfer.discharge _ _ (HFin q5) _ _ q7 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                     exact Transfer.doneClose _ _ q26); clear j; intro capture j); omega)]

theorem fan_cap (n : ℕˢ) : fan A T n ≤ fan A T (2*t.m) := by
  unfold fan
  refine Sub.join_mono (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                   (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                                   ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * Tilt.m t)) J) ‹Plot x›))) (legal_auto n J))) (Plot.app (Plot.app (Plot.app
                                   (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto (Tilt.Goal t V) J)) (Plot.app (Plot.app (Plot.app (legal_col J) (legal_auto V J)) (legal_auto A J)) ‹Plot x›)) (Plot.app (lT J) ‹Plot x›))
                                   (legal_auto ⊥ J)) ?_
  intro k
  rw [if_pos (show hval k < 2*t.m by (suffices q0 : ∀ (capture : ℕ) (k : Fin (Nat.cast (nat_lit 2) * capture)), k.val < Nat.cast (nat_lit 2) * capture from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q5 := 2 * Tilt.m t
                                         have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                           (@Transfer.tr_std q1 ℕ _)) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q4 :);
                                           have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q23 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q8.run i)))
                                           (q10 : Rep q8.stage k q9) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q8)) :); have q12 := (Transfer.Prog.models_push _
                                           (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                           (HFin q5) _ k _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q5 k) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval k) _ (fun i =>
                                           (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _
                                           (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std _ ℕ _))
                                           (@Rep.reidx q1 _ _ _ q2 q3 q8)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * Tilt.m t) _ (fun i => Nat.cast 2 * q2 (q8.run i)) q15 q17 :);
                                           have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :); have q21 := (fun (q20 : ShelfModel.Sample) => q0 (q2 (q8.run q20)) (q9 q20) :); (Transfer.doneBase q8.stage _
                                           (Transfer.finish _ _ q19 q21) :) :); (Transfer.discharge _ _ (HFin q5) _ _ q7 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                                         exact Transfer.doneClose _ _ q26); clear k; intro capture k); omega)]
  split_ifs <;> simp
/-- Deterministic step inequality by toggling the corner entry:
the two images together span at least the input at that corner
(on the last row). -/
theorem corner (i : t.Row) (j : t.Col) :
    (T j ⊔ line (fan A T (hval j)) i).dim ≤
      (through (fan A T (hval j + 1)) (hval i+1) -
        through (fan A T (hval j + 1)) (hval i)) +
      (through (fan (toggle i j A) T (hval j + 1)) (hval i+1) -
        through (fan A T (hval j)) (hval i+1)) := by
  have h : hval j < hval j + 1 := by (suffices q0 : ∀ (capture : ℕ) (j : Fin (Nat.cast 2 * capture)), j.val < j.val + 1 from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q5 := 2 * Tilt.m t
                                         have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Tilt.m t) q2) => have q4 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                           (@Transfer.tr_std q1 ℕ _)) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q4 :);
                                           have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q22 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (Nat.cast 2 * q2 (q8.run i)))
                                           (q10 : Rep q8.stage j q9) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (Tilt.m t)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std _ ℕ _)) (@Rep.reidx q1 _ _ _ q2 q3 q8)) :); have q12 := (Transfer.Prog.models_push _
                                           (fun ρ => ℕ) (fixed ℕ) _ q5 _ (fun i => Nat.cast 2 * q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2)
                                           (HFin q5) _ j _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q5 j) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i =>
                                           (q9 i).val) (@Transfer.Prog.models_empty q8.stage) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval j) 1) _
                                           (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q15 (@Transfer.tr_std _ ℕ _)) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j + 1) _ (fun i => (q9 i).val + 1) q15 q16 :);
                                           have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => q0 (q2 (q8.run q19)) (q9 q19) :); (Transfer.doneBase q8.stage _
                                           (Transfer.finish _ _ q18 q20) :) :); (Transfer.discharge _ _ (Tilt.Col t) _ _ q7 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                         exact Transfer.doneClose _ _ q25); clear j; intro capture j); omega
  apply cross
  · conv_lhs => unfold fan
    refine Sub.join_le (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ρ.1.2 < ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ)
                                   (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                                   ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (2 * Tilt.m t)) J) ‹Plot x›))) (legal_auto (hval j) J))) (Plot.app (Plot.app
                                   (Plot.app (Plot.app (Hom.legal_image J) (legal_auto V J)) (legal_auto (Tilt.Goal t V) J)) (Plot.app (Plot.app (Plot.app (legal_col J) (legal_auto V J)) (legal_auto A J)) ‹Plot x›)) (Plot.app
                                   (lT J) ‹Plot x›)) (legal_auto ⊥ J)) ?_
    intro k
    split_ifs with e
    · refine le_inf (fan_part A k (e.trans h)) ?_
      rw [← toggle_col i j A k (by rintro rfl; exact lt_irrefl _ e)]
      exact fan_part _ k (e.trans h)
    · exact bot_le
  · exact (toggle_span ..).trans (sup_le_sup (fan_part A j h) (fan_part _ j h))

end OAI.NumberTheory.RankCircuits.XTR.Dither
