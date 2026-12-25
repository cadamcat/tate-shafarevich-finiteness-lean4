-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lanes
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Rehearse
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Spool

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Dither
variable {I R : NSA.Obj.{0}} [HFinite I] [HFinite R]

section
variable {Ω Z : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
    [HFinite Z] [Nonempty Z]

/-- Sufficient to chart samples with leftover. -/
theorem sampler (small : accuracy.Mod (hcard I)) {act : HPerm (Packet I) → HPerm Ω}
    (e : HEquiv (Lane I lanes) (Ω ×ᵢ Z))
    (rule : ∀ p x, ifst (e (relay p x)) = act p (ifst (e x))) :
    Nonempty (Sampling act) := by
  have l := laneTest small
  have o : HFinite Ω := inferInstance
  have n : Nonempty Ω := inferInstance
  have q : (hcard Z : ℝˢ) ≤ hcard (Lane I lanes) := by
    have ne : Nonempty (HEquiv (Lane I lanes) (Ω ×ᵢ Z)) := ⟨e⟩
    (suffices q0 : ∀ (capture : ℕ) {I Ω Z : Type}, Nonempty ((Fin capture → (I → Bool) × Bool) ≃ Ω × Z) → Finite Ω → Nonempty Ω → LE.le (α := ℝ) (Nat.cast (Nat.card Z)) (Nat.cast (Nat.card (Fin capture → (I → Bool) × Bool))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q6 := GermKit.U.standard Type
        let q22 := Lane I lanes
        have q44 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard q22)
        have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 690000000) q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q2 i))
          (@Transfer.Prog.models_empty q1) q12 :); have q72 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :);
          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q14 (@Transfer.tr_std q1 Type Bool) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet I) _ (fun i => q4 i → Bool) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q17
          (@Transfer.tr_std q1 Type Bool) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj (Packet I) Bit) _ (fun i =>
          (q4 i → Bool) × Bool) q13 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (q2 i) → (q4 i → Bool) × Bool)
          (@Transfer.Prog.models_empty q1) q21 :); have q70 := (fun (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 Ω q7) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Ω _ q7 (@Transfer.Prog.models_empty q1) q8 :);
          have q68 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q1 Z q9) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Z _ q9 q24 q10 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj Ω Z) _ (fun i => q7 i × q9 i) q23 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q27 :); have q29 := (Transfer.tr_nonempty
          (HEquiv q22 (ProdObj Ω Z)) _ q28 :); have q67 := (fun (q30 : Reidx q1) (q31 : ∀ (i : ShelfModel.Sample), Nonempty ((Fin (q2 (q30.run i)) → (q4 (q30.run i) → Bool) × Bool) ≃ q7 (q30.run i) × q9 (q30.run i))) =>
          have q32 := (Transfer.tr_fact (IsHFinite Ω) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q6 _ Ω _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q6 _ Ω q7 q8 q30))) :); have q66 := (fun
          (q33 : Reidx q30.stage) (q34 : ∀ (i : ShelfModel.Sample), Finite (q7 (q30.run (q33.run i)))) => have q35 := (Transfer.tr_nonempty _ _ (Rep.reidx (Rep.reidx q8 q30) q33) :); have q65 := (fun (q36 : Reidx q33.stage)
          (q37 : ∀ (i : ShelfModel.Sample), Nonempty (q7 (q30.run (q33.run (q36.run i))))) => have q38 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q30) q33) q36 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Z _ (fun i => q9
          (q30.run (q33.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Z) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hcard Z) _ (fun i => Nat.card (q9 (q30.run (q33.run (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard Z)) _ q41 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard Z)) _ (fun i => Nat.cast (Nat.card (q9 (q30.run (q33.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) q42 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q2 (q30.run (q33.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q30) q33) q36) :);
          have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q2 (q30.run (q33.run (q36.run i)))))
          (@Transfer.Prog.models_empty q36.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q4 (q30.run (q33.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q30) q33) q36) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q48 (@Transfer.tr_std q36.stage Type Bool) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Packet I) _ (fun i => q4 (q30.run (q33.run (q36.run i))) → Bool) (@Transfer.Prog.models_empty q36.stage) q50 :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q51 (@Transfer.tr_std q36.stage Type Bool) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :);
          have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj (Packet I) Bit) _ (fun i => (q4 (q30.run (q33.run (q36.run i))) → Bool) × Bool) q47 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (q2 (q30.run (q33.run (q36.run i)))) → (q4 (q30.run (q33.run (q36.run i))) → Bool) × Bool)
          (@Transfer.Prog.models_empty q36.stage) q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q22) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q22) _ (fun i => Nat.card (Fin
          (q2 (q30.run (q33.run (q36.run i)))) → (q4 (q30.run (q33.run (q36.run i))) → Bool) × Bool)) (@Transfer.Prog.models_empty q36.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard q22)) _
          (fun i => Nat.cast (Nat.card (Fin (q2 (q30.run (q33.run (q36.run i)))) → (q4 (q30.run (q33.run (q36.run i))) → Bool) × Bool))) q43 (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q58) :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q59 :); have q63 := (fun (q61 : ShelfModel.Sample) => q0 _ (q31 (q33.run (q36.run q61))) (q34 (q36.run q61)) (q37 q61) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q60 q63) :) :);
          (Transfer.dischargeProof _ _ _ n _ q35 q65 :) :); (Transfer.dischargeProof _ _ _ o _ q32 q66 :) :); (Transfer.dischargeProof _ _ _ ne _ q29 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
          (Type 1) Type) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q74 :)
        exact Transfer.doneClose _ _ q76); rename_i qc5 qc4 qc3 qc2 qc1 qc0; clear I qc5 Ω Z qc4 qc3 qc2 qc1 qc0 sampler small act e rule l o n ne; intro capture I Ω Z ne o n)
    obtain ⟨e⟩ := ne
    rw [Nat.card_congr e,Nat.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_left _ Nat.card_pos
  have : Testable Z := by rw [testable_iff_card] at l ⊢; (set_option backward.isDefEq.respectTransparency false in
                                                          let qq2 : (Hy ℝ) := hnatCast (hcard Z)
                                                          have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                                                          let qq6 := Q 503000000
                                                          have qq8 := fun (qq3 : Tropic.Good qq5 false false qq6) => @Iff.mp (0 < qq6) (¬Tropic.Good qq5 true true qq6) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq6) (@And.left _ _
                                                            (@Q_large _)) (Tropic.Step.of_zero qq5 qq6 true qq3)
                                                          let qq9 := Tropic.Step.one qq5
                                                          have qq10 := Tropic.Step.cmp_link qq5 (Scale.v accuracy) qq6 qq9 (@And.right _ _ (@QS_cmp _)) qq8
                                                          have qq12 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq9) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast (hcard
                                                            (Lane I lanes))) fun h => Tropic.Op.sub qq5 qq2 (hnatCast (hcard (Lane I lanes)))) }) 2 (hnatCast (hcard (Lane I lanes))) 7 rfl rfl
                                                          have qq13 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq9) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast (hcard
                                                            (Lane I lanes))) fun h => Tropic.Op.sub qq5 qq2 (hnatCast (hcard (Lane I lanes)))) }) 3 (Tropic.Op.sub qq5 qq2 (hnatCast (hcard (Lane I lanes)))) 7 rfl rfl
                                                          have qq14 := Tropic.Op.leSub qq5 qq2 (hnatCast (hcard (Lane I lanes)))
                                                          have qq15 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 qq2 (hnatCast (hcard (Lane I lanes))))) qq14 q
                                                          have qq24 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq9) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast (hcard
                                                            (Lane I lanes))) fun h => Tropic.Op.sub qq5 qq2 (hnatCast (hcard (Lane I lanes)))) }) 0 qq9 7 rfl rfl
                                                          have qq27 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq9) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast (hcard
                                                            (Lane I lanes))) fun h => Tropic.Op.sub qq5 qq2 (hnatCast (hcard (Lane I lanes)))) }) 1 qq2 7 rfl rfl
                                                          have qq28 := Tropic.checked qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq9) fun h => qq2) (Tropic.fork qq5 2 (fun h => hnatCast (hcard (Lane I lanes)))
                                                            fun h => Tropic.Op.sub qq5 qq2 (hnatCast (hcard (Lane I lanes)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                          have qq30 := fun (qq1 : ¬Grow horizonH qq2 1) => have qq20 := (fun (qq18 : Tropic.Good qq5 true true qq2) => have qq19 := (Tropic.Step.sign_zero qq5 qq2 (trop_hnatCast
                                                            (hcard Z)) qq18 :); (Tropic.Step.cmp_z qq5 horizonH qq2 qq9 qq1 qq19 :) :); have qq22 := (fun (qq11 : ¬Tropic.Cmp qq5 (Tropic.Step.two qq5) qq2 (hnatCast (hcard
                                                            (Lane I lanes)))) => have qq16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ qq12 qq11) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ qq13 qq15) :); have qq17 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 _ _ qq2 _
                                                            (@Tropic.Lin.radd qq5 _ _ _ (@Tropic.spot_intro qq5 _ 3 _ 7 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 2 _ 7 rfl rfl) qq2 _ (@Tropic.spot_intro qq5 _ 1 qq2 7 rfl rfl)
                                                            (@Tropic.Op.subRow qq5 qq2 _))) _ qq16 :); (Tropic.Lin.finish qq5 ({ base := 7, env := Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq9) fun h => qq2) (Tropic.fork qq5 2
                                                            (fun h => hnatCast (hcard (Lane I lanes))) fun h => Tropic.Op.sub qq5 qq2 (hnatCast (hcard (Lane I lanes)))) }) true qq2 true (Tropic.Pack.spot (Nat.pow 7 1))
                                                            (@Tropic.spot_intro qq5 _ 1 qq2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 7 3))))) qq17 0 (@Tropic.checked qq5 _ _ 7 rfl rfl) qq20 :) :); have qq23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq22)
                                                            (Tropic.Step.cmp_z qq5 horizonH qq2 qq9 qq1) :); have qq25 := (Tropic.Mag.weak _ _ _ _ _ _ qq12 _ _ qq24 l qq23 (Tropic.Mag.rootMark qq5 horizonH) :);
                                                            have qq26 := (Tropic.Mag.plus _ _ _ _ qq25 _ (@Tropic.Mag.weak qq5 _ _ _ qq2 _ (@Tropic.spot_intro qq5 _ 1 qq2 7 rfl rfl) _ _ qq12 (Classical.byContradiction qq22)
                                                            (Tropic.Step.cmp_z qq5 horizonH qq2 qq9 qq1) (@Tropic.Mag.twoMark qq5 _)) :); have qq29 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq27 qq1 qq10 _ qq26 qq28 :);
                                                            (Tropic.Mag.finish _ _ qq29 :)
                                                          exact Classical.byContradiction qq30)

  refine ⟨⟨(fun x => ifst (e x)),by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
                                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                      Type) (GermKit.U.standard Type) Transfer.Prog.empty Ω) Z) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
                                      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
                                      (HEquiv (Lane I lanes) (Ω ×ᵢ Z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                      (GermKit.U.standard Type) Transfer.Prog.empty (Lane I lanes)) (Ω ×ᵢ Z)) e) J) ‹Plot x›))),?_,rule⟩⟩
  intro H t lt
  have k : Legal (fun a : (Ω ×ᵢ Z) => t (ifst a)) := by exact fun I => plot_fun fun J r x a => Plot.app (lt J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Ω) Z) J) ‹Plot x›))
  rw [ravg_reindex e (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane I lanes) (Ω ×ᵢ Z)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane I lanes)) (Ω ×ᵢ Z)) e) J) ‹Plot x›))
    (HEquiv.equiv e).bijective k,ravg_prod k]
  simp

end

def rainBits := Qbits 509600000 + (Qbits 509400000 + Qbits 509050000)

theorem rain_card : hcard Rain = 2 ^ rainBits := by
  have e : hcard Rain = breadth * ((courses+1)*skips) := by (suffices q0 : ∀ (capture : ℕ), ∀ (x2 : ℕ), ∀ (x3 : ℕ), @Eq ℕ (@Nat.card (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x2 (@OfNat.ofNat ℕ
                                                               (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x3)))) (@HMul.hMul ℕ ℕ ℕ _ capture (@HMul.hMul ℕ ℕ ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x2
                                                               (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x3)) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q15 := courses + 1
                                                                have q27 := @instMulHy._proof_1 ℕ instMulNat breadth (q15 * skips)
                                                                have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509600000) q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ breadth _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
                                                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Throw _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q9 :); have q36 := (fun
                                                                  (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 509400000) q4) => have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat height 1) _
                                                                  (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4 (@Transfer.Prog.models_empty q1) q5) (@Transfer.tr_std q1 ℕ _)) :);
                                                                  have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q4 i - 1) (@Transfer.Prog.models_empty q1) q11 :);
                                                                  have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12 (@Transfer.tr_std q1 ℕ 1) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q15 _ (fun i => q4 i - 1 + 1)
                                                                  (@Transfer.Prog.models_empty q1) q14 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                  (GermKit.U.standard Type) _ Level _ (fun i => Fin (q4 i - 1 + 1)) (@Transfer.Prog.models_empty q1) q17 :); have q34 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1
                                                                  (QN 509050000) q6) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _ q6 (@Transfer.Prog.models_empty q1) q7 :);
                                                                  have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Jog _ (fun i =>
                                                                  Fin (q6 i)) q18 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                  (GermKit.U.standard Type) _ (ProdObj Level Jog) _ (fun i => Fin (q4 i - 1 + 1) × Fin (q6 i)) q10 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Rain _ (fun i => Fin (q2 i) × Fin (q4 i - 1 + 1) × Fin (q6 i))
                                                                  (@Transfer.Prog.models_empty q1) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Rain) _ q25 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@instMulHy._proof_1 ℕ instMulNat q15 skips) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q6 q16 q7) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                  (q15 * skips) _ (fun i => (q4 i - 1 + 1) * q6 i) q8 q28 :); have q30 := (Transfer.tr_eq _ _ (hcard Rain) _ _ _ q26 (Transfer.Prog.rep_read _ _ _ _ _ q27 _ q29) :);
                                                                  have q32 := (fun (q31 : ShelfModel.Sample) => q0 (q2 q31) (q4 q31) (q6 q31) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q30 q32) :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
                                                                exact Transfer.doneClose _ _ q40); intro capture capture capture); simp
  rw [e,count,rainBits]
  have mul (a b : ℕˢ) : (2:ℕˢ)^(a+b) = 2^a * 2^b := by (suffices q0 : ∀ (a b : ℕ), HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) (a + b) = HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) a * HPow.hPow (α := ℕ) (Nat.cast (nat_lit 2)) b from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           have q13 := @instMulHy._proof_1 ℕ instMulNat ((2 ^ a : (NSA.Obj.El (fixed ℕ))) :) ((2 ^ b : (NSA.Obj.El (fixed ℕ))) :)
                                                           have q26 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1)
                                                             (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                             (fixed ℕ) _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 a) _
                                                             (@Transfer.Prog.models_push q1 _ _ _ _ a _ q2 q7 q3) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ a : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
                                                             Nat.cast 2 ^ q2 i : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) q14 :); have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 b q4) =>
                                                             have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ q4 q8 q5 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat a b) _ q9 :);
                                                             have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (a + b) _ (fun i => q2 i + q4 i) q7 q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                                             (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (a + b)) _ q11 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 b) _
                                                             (@Transfer.Prog.models_push q1 _ _ _ _ b _ q4 q7 q5) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((2 ^ b : (NSA.Obj.El (fixed ℕ))) :) _ ((fun i =>
                                                             Nat.cast 2 ^ q4 i : (ShelfModel.Sample → ℕ)) :) q15 q16 :); have q18 := (Transfer.tr_eq _ _ _ _ _ _ q12 (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q17) :); have q20 := (fun
                                                             (q19 : ShelfModel.Sample) => q0 (q2 q19) (q4 q19) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q18 q20) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                             (@Transfer.tr_std q1 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                                                           exact Transfer.doneClose _ _ q26); clear a b; intro a b); exact pow_add ..
  rw [mul,mul]; rfl

theorem rain_few : pound.Mod (rainBits : ℝˢ) := by
  unfold rainBits; push_cast; (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (Hy ℝ) := hnatCast (Qbits 509600000) + (hnatCast (Qbits 509400000) + hnatCast (Qbits 509050000))
                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                               let q6 := Slack 692000000
                               let q7 := Tropic.Step.zero q5
                               have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                               let q10 := Tropic.Step.one q5
                               have q11 := Tropic.Step.cmp_link q5 (Scale.v pound) q6 q10 (@And.right _ _ (@SlackS_cmp _)) q9
                               let q12 := hlog (Q 509050000)
                               let q13 := Q 0
                               have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q12) q13) (Q 509999999))
                               have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                               have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q17 := Tropic.Op.sub q5 (hnatCast (Qbits 509050000)) (2 * q12)
                               let q18 := hlog (Q 509600000)
                               let q19 := Tropic.Op.sub q5 (hnatCast (Qbits 509600000)) (2 * q18)
                               let q20 := hlog (Q 509400000)
                               let q21 := Tropic.Op.sub q5 (hnatCast (Qbits 509400000)) (2 * q20)
                               let q22 := chainLog 509600000
                               let q23 : (Tropic.Basis q5) := { base := 35, env := Tropic.fork q5 13 (Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q10) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q12))
                                                                  (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q17) (Tropic.fork q5 5 (fun h => q13) fun h => Tropic.Step.cost q5 q13))) (Tropic.fork q5 9 (Tropic.fork q5 7
                                                                  (fun h => Q 509999999) (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q6)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => hnatCast
                                                                  (Qbits 509400000)) fun h => hnatCast (Qbits 509050000)) (Tropic.fork q5 12 (fun h => hnatCast (Qbits 509400000) + hnatCast (Qbits 509050000)) fun h => hnatCast
                                                                  (Qbits 509600000))))) (Tropic.fork q5 20 (Tropic.fork q5 16 (Tropic.fork q5 14 (fun h => 2 * q18) (Tropic.fork q5 15 (fun h => q18) fun h => q19)) (Tropic.fork q5 18
                                 (Tropic.fork q5 17 (fun h => 2 * q20) fun h => q20) (Tropic.fork q5 19 (fun h => q21) fun h => 2 * q12))) (Tropic.fork q5 23 (Tropic.fork q5 21 (fun h => Tropic.Step.cost q5 q18) (Tropic.fork q5 22 (fun h =>
                                 Tropic.Step.cost q5 q20) fun h => Tropic.Step.cost q5 (chainLog 509400000))) (Tropic.fork q5 25 (Tropic.fork q5 24 (fun h => chainLog 509400000) fun h => q22) (Tropic.fork q5 26 (fun h =>
                                 Tropic.Op.sub q5 q20 (chainLog 509400000)) fun h => Tropic.Op.sub q5 q18 q22)))) }
                               have q24 := Tropic.spot_intro q5 q23 2 (Tropic.Step.cost q5 q12) 35 rfl rfl
                               have q25 := Tropic.Mag.marked _ _ _ _ _ q24 (Tropic.Mag.rightMark _ _ _ _ q15)
                               have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q10 35 rfl rfl))) _ q25
                               have q29 := fun (q27 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 q7 q12) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q5 q12 true q27)
                               let q30 := Tropic.Step.two q5
                               have q31 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q12) q13) (Q 509999999))
                               have q32 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q23 3 q12 35 rfl rfl) _ _ q24 (Tropic.Step.cost_lb q5 q12) q29 q31
                               have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 10 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 11 _ 35 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q23 12 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 12 _ 35 rfl rfl) q2 _
                                 (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) rfl))
                               have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 q23 _ _ (@Tropic.spot_intro q5 q23 14 _ 35 rfl rfl) q18 _ (@Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ q18 _ 1 2 rfl
                                 (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q19 _ (@Tropic.spot_intro q5 q23 16 q19 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 14 _ 35 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q23 13 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                               have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 q23 _ _ (@Tropic.spot_intro q5 q23 17 _ 35 rfl rfl) q20 _ (@Tropic.spot_intro q5 q23 18 q20 35 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ q20 _ 1 2 rfl
                                 (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q21 _ (@Tropic.spot_intro q5 q23 19 q21 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 17 _ 35 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q23 10 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                               have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q5 q23 _ _ (@Tropic.spot_intro q5 q23 20 _ 35 rfl rfl) q12 _ (Tropic.spot_intro q5 q23 3 q12 35 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ q12 _ 1 2 rfl
                                 (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 q17 _ (Tropic.spot_intro q5 q23 4 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 20 _ 35 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q23 11 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                               have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q35) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
                               have q40 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q18) q13) (Q 509999999))
                               have q41 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q40)
                               have q42 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 21 _ 35 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q41)
                               have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ q42
                               have q46 := fun (q44 : Tropic.Good q5 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q5 true true q18) (Tropic.Op.ltNot q5 q7 q18) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q5 q18 true q44)
                               have q47 := Tropic.spot_intro q5 q23 21 (Tropic.Step.cost q5 q18) 35 rfl rfl
                               have q48 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q18) q13) (Q 509999999))
                               have q49 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q5 q18) q46 q48
                               have q52 := @Iff.mp _ (¬Tropic.Cmp q5 q18 q13 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                               have q55 := fun (q53 : Tropic.Good q5 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 q7 q13) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q13 true q53)
                               have q56 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 q13) q55 q48
                               have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q23 _ q13 _ (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q40))) _ q56
                               have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ q57
                               have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) q52 q11 _ q58 (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q60 := Tropic.spot_intro q5 q23 7 (Q 509999999) 35 rfl rfl
                               have q61 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
                               have q62 := @Iff.mp _ (¬Tropic.Cmp q5 q13 (Q 509999999) q10) (@Iff.refl _) (Q_gap q61)
                               have q63 := Tropic.Mag.weak _ _ _ q30 _ _ q60 _ _ (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q62) q48
                               have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q23 _ _ _ (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q40)) _ q63
                               have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ q64
                               have q66 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))))) 35 rfl rfl
                               have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ q60 q62 q11 _ q65 q66
                               have q69 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                               have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q69 q11 _ (@Tropic.Mag.weak q5 q23 _ _ q6 _
                                 (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.leftMark q5 _ _ q18 q41)) (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q77 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 q23 _ _ (@Tropic.spot_intro q5 q23 14 _ 35 rfl rfl) q18 _ (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ q18 _ 1 2 rfl
                                 (@Tropic.Op.castRow q5 2)))
                               have q78 := Tropic.Lin.rzPlus _ _ _ q77 _ (@Tropic.Lin.radd q5 q23 q19 _ (Tropic.spot_intro q5 q23 16 q19 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 14 _ 35 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q23 13 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                               have q79 := Tropic.spot_intro q5 q23 13 (hnatCast (Qbits 509600000)) 35 rfl rfl
                               have q80 := Tropic.Lin.ofGood _ _ true q19 false _ _ q79 (trop_hnatCast (Qbits 509600000))
                               have q103 := @Iff.mp _ (¬Tropic.Cmp q5 q20 q13 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                               have q104 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q20 q13) (Q 509999999)) (Scale.v pound))
                               have q105 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q104)
                               have q106 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q105)
                               have q107 := Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.weak q5 q23 _ q30 q13 _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 q13) q55
                                 (@Tropic.Mag.twoMark q5 _))
                               have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ q107
                               have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) q103 q11 _ q108 (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.marked q5 q23 _ _ _
                                 (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q104))) _ (@Tropic.Mag.weak q5 q23 _ q30 _ _ q60 _ _ (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl)
                                 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q62) (@Tropic.Mag.twoMark q5 _)))
                               have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ q60 q62 q11 _ q110 q66
                               have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q69 q11 _ (@Tropic.Mag.weak q5 q23 _ _ q6 _
                                 (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.rightMark q5 _ _ _ q104)) (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q113 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q109 q111) q112
                               have q116 := fun (q114 : Tropic.Good q5 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q5 true true q20) (Tropic.Op.ltNot q5 q7 q20) (@And.left _ _ (@logQ_large _)) (Tropic.Step.of_zero q5 q20 true q114)
                               have q117 := Tropic.spot_intro q5 q23 22 (Tropic.Step.cost q5 q20) 35 rfl rfl
                               have q118 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q20 q13) (Q 509999999)) (Scale.v pound))
                               have q119 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q23 18 q20 35 rfl rfl) _ _ q117 (Tropic.Step.cost_lb q5 q20) q116 q118
                               have q128 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) (chainLog 509400000)) q18) q13) (Q 509999999))
                               have q129 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q128)
                               have q130 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q129)
                               have q131 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 23 _ 35 rfl rfl) q130
                               have q132 := Tropic.spot_intro q5 q23 24 (chainLog 509400000) 35 rfl rfl
                               have q133 := @Nat.le_of_ble_eq_true (Nat.succ 509050000) 509400000 rfl
                               have q134 := @Iff.mp _ (¬Tropic.Cmp q5 (chainLog 509050000) (chainLog 509400000) q10) (@Iff.refl _) (chainLog_gap q133)
                               have q135 := Tropic.spot_intro q5 q23 23 (Tropic.Step.cost q5 (chainLog 509400000)) 35 rfl rfl
                               have q136 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) (chainLog 509400000)) q18) q13) (Q 509999999))
                               have q137 := Tropic.Mag.weak _ _ _ q30 _ _ q132 _ _ q135 (Tropic.Step.cost_lb q5 (chainLog 509400000)) (Tropic.Step.cmp_z _ _ _ _ q134) q136
                               have q138 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q131 _ q137)
                               have q140 := Tropic.spot_intro q5 q23 26 (Tropic.Op.sub q5 q20 (chainLog 509400000)) 35 rfl rfl
                               have q141 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q20 _) (@chainLog_def _))
                               have q145 := fun (q139 : ¬Tropic.Promo q5 true q20 (chainLog 509400000)) => have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))
                                 (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q132 q139) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q140 q141) :); have q143 := (Tropic.Lin.plus _ _ _ _ _
                                 (@Tropic.Lin.ofZero q5 q23 _ q20 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 26 _ 35 rfl rfl) _ _ q132 q20 _ (Tropic.spot_intro q5 q23 18 q20 35 rfl rfl)
                                 (@Tropic.Op.subRow q5 q20 _))) _ q142 :); (Tropic.Lin.finish q5 q23 true q20 true (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.spot_intro q5 q23 18 q20 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))))) q143 0 (@Tropic.checked q5 q23 _ 35 rfl rfl)
                                                                              (@Iff.mp _ _ (Tropic.Op.ltNot q5 q7 q20) (@And.left _ _ (@logQ_large _))) :)
                               have q146 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q145)
                               have q147 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q5 q23 18 q20 35 rfl rfl) _ _ q132 q146 q116 q136
                               have q149 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 q23 _ _ (@Tropic.spot_intro q5 q23 17 _ 35 rfl rfl) q20 _ (Tropic.spot_intro q5 q23 18 q20 35 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ q20 _ 1 2 rfl
                                 (@Tropic.Op.castRow q5 2)))
                               have q150 := Tropic.Lin.rzPlus _ _ _ q149 _ (@Tropic.Lin.radd q5 q23 q21 _ (Tropic.spot_intro q5 q23 19 q21 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 17 _ 35 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q23 10 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                               have q151 := Tropic.spot_intro q5 q23 10 (hnatCast (Qbits 509400000)) 35 rfl rfl
                               have q152 := Tropic.Lin.ofGood _ _ true q21 false _ _ q151 (trop_hnatCast (Qbits 509400000))
                               have q169 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q5 q23 _ (@Tropic.Lin.radd q5 q23 _ _ (@Tropic.spot_intro q5 q23 27 _ 35 rfl rfl) q22 _ (Tropic.spot_intro q5 q23 25 q22 35 rfl rfl) q18 _
                                 (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) (@Tropic.Op.subRow q5 q18 q22)))
                               have q171 := Tropic.spot_intro q5 q23 27 (Tropic.Op.sub q5 q18 q22) 35 rfl rfl
                               have q172 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q18 q22)) (Tropic.Op.eqSub q5 q18 q22) (chainLog_def 509600000)
                               have q174 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 509600000 rfl
                               have q175 := @Iff.mp _ (¬Tropic.Cmp q5 (chainLog 509400000) q22 q10) (@Iff.refl _) (chainLog_gap q174)
                               have q177 := fun (q168 : ¬Tropic.Cmp q5 q30 q22 q18) => have q170 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) q168 :); have q173 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q170 (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q171 q172) :);
                                 (Tropic.Lin.finish q5 q23 false q22 true (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.spot_intro q5 q23 25 q22 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))
                                    (Tropic.Pack.spot (Nat.pow 35 27)))) (Tropic.Lin.plus _ _ _ _ _ q169 _ q173) 0 (@Tropic.checked q5 q23 _ 35 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q175) :)
                               have q178 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 25 q22 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) (Classical.byContradiction q177) (Tropic.Step.cmp_z _ _ _ _ q175) q136
                               have q179 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q23 _ q30 q18 _ (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) _ _ q47 (Tropic.Step.cost_lb q5 q18) q46 q136) _ q178
                               have q180 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _
                                 (@Tropic.Mag.marked q5 q23 _ q18 _ q47 (@Tropic.Mag.rightMark q5 _ _ q18 q129))) _ q179
                               have q181 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 21)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 35 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))))) 35 rfl rfl
                               have q182 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 25 q22 35 rfl rfl) q175 q11 _ q180 q181
                               have q183 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.marked q5 q23 _ q13 _
                                 (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q128))) _ (@Tropic.Mag.weak q5 q23 _ q30 q13 _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 q13) q55 q136))
                               have q184 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) q52 q11 _ q183 (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q186 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.marked q5 q23 _ _ _
                                 (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q128)) _ (@Tropic.Mag.weak q5 q23 _ q30 _ _ q60 _ _ (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl) (Tropic.Step.cost_lb q5
                                 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q62) q136))
                               have q187 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ q60 q62 q11 _ q186 q66
                               have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q69 q11 _ (@Tropic.Mag.weak q5 q23 _ _ q6 _
                                 (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q129)))
                                 (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q194 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q13 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                               have q195 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q12 q13) (Q 509999999)) (Scale.v pound))
                               have q196 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q195)
                               have q197 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q196)
                               have q198 := Tropic.Mag.plus _ _ _ _ q197 _ (@Tropic.Mag.weak q5 q23 _ q30 q13 _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 q13) q55
                                 (@Tropic.Mag.twoMark q5 _))
                               have q199 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ q198
                               have q200 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) q194 q11 _ q199 (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q201 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.marked q5 q23 _ _ _
                                 (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q195))) _ (@Tropic.Mag.weak q5 q23 _ q30 _ _ q60 _ _ (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl)
                                 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q62) (@Tropic.Mag.twoMark q5 _)))
                               have q202 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ q60 q62 q11 _ q201 q66
                               have q203 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q69 q11 _ (@Tropic.Mag.weak q5 q23 _ _ q6 _
                                 (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.rightMark q5 _ _ _ q195)) (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q204 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q200 q202) q203
                               have q218 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 q23 _ _ (@Tropic.spot_intro q5 q23 20 _ 35 rfl rfl) q12 _ (Tropic.spot_intro q5 q23 3 q12 35 rfl rfl) 1 2 (@Tropic.Op.scaleMul q5 _ q12 _ 1 2 rfl
                                 (@Tropic.Op.castRow q5 2)))
                               have q219 := Tropic.Lin.rzPlus _ _ _ q218 _ (@Tropic.Lin.radd q5 q23 q17 _ (Tropic.spot_intro q5 q23 4 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q5 q23 20 _ 35 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q23 11 _ 35 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                               have q220 := Tropic.spot_intro q5 q23 11 (hnatCast (Qbits 509050000)) 35 rfl rfl
                               have q221 := Tropic.Lin.ofGood _ _ true q17 false _ _ q220 (trop_hnatCast (Qbits 509050000))
                               have q235 := Tropic.checked q5 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4)))))))) 35 rfl rfl
                               have q237 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.marked q5 q23 _ q13 _
                                 (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q14))) _ (@Tropic.Mag.weak q5 q23 _ q30 q13 _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) _ _
                                 (@Tropic.spot_intro q5 q23 6 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 q13) q55 q31))
                               have q238 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 5 q13 35 rfl rfl) q194 q11 _ q237 (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q239 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.marked q5 q23 _ _ _
                                 (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q14)) _ (@Tropic.Mag.weak q5 q23 _ q30 _ _ q60 _ _ (@Tropic.spot_intro q5 q23 8 _ 35 rfl rfl) (Tropic.Step.cost_lb q5 (Q 509999999))
                                 (Tropic.Step.cmp_z _ _ _ _ q62) q31))
                               have q240 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ q60 q62 q11 _ q239 q66
                               have q242 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q69 q11 _ (@Tropic.Mag.weak q5 q23 _ _ q6 _
                                 (Tropic.spot_intro q5 q23 9 q6 35 rfl rfl) q10 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q9 (@Tropic.Mag.leftMark q5 _ _ q12 q15)) (@Tropic.checked q5 q23 _ 35 rfl rfl)
                               have q244 := fun (q1 : ¬Scale.Mod pound q2) => have q72 := (fun (q39 : Tropic.Cmp q5 q30 q2 q18) => have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q5 q23 _ q30 q2 _
                                 (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q18 _ (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) q39 (@Tropic.Step.cmp_z q5 _ q2 q10 q1) q48) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q43 _ q50) (@Tropic.checked q5 q23 _ 35 rfl rfl) :);
                                 have q68 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q59) q67 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q68 q70) :) :); have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                 (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) q72 :); have q74 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 15)) q73 2 :); have q98 := (fun (q75 : Tropic.Cmp q5 q30 q2 q19) => have q88 := (fun
                                 (q85 : Tropic.Good q5 true false q19) => have q86 := (Tropic.Step.sign_zero _ _ q85 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) (@And.right _ _ (@Qbits_cmp _))) :); (Tropic.Step.cmp_link _ _ _ _ q75
                                 (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) q86 :) :); have q90 := (fun (q76 : ¬Tropic.Cmp q5 q30 q19 q18) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                 (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) q76 :); have q82 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q81 2 :); have q83 := (Tropic.Lin.plus _ _ _ _
                                 (Tropic.Pack.spot (Nat.pow 35 13)) q80 _ q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q78) _ q83 :); (Tropic.Lin.finish q5 q23 true q19 false (Tropic.Pack.spot
                                 (Nat.pow 35 16)) (Tropic.spot_intro q5 q23 16 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 1)
                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) 2))) q84 0
                                 (@Tropic.checked q5 q23 _ 35 rfl rfl) q88 :) :); have q91 := (Tropic.Step.cmp_link _ _ _ _ q75 (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _
                                 (Tropic.spot_intro q5 q23 16 q19 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 15 q18 35 rfl rfl) (Classical.byContradiction q90) q91 q48 :); have q93 := (Tropic.Mag.plus _ _ _ _
                                 (@Tropic.Mag.weak q5 q23 _ q30 q2 _ (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q19 _ (Tropic.spot_intro q5 q23 16 q19 35 rfl rfl) q75 (@Tropic.Step.cmp_z q5 _ q2 q10 q1) q48) _ q92 :);
                                 have q94 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q49 _ q93) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _
                                 (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q1 q11 _ q94 (@Tropic.checked q5 q23 _ 35 rfl rfl) :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q59) q67 :); (Tropic.Mag.finish _ _
                                 (Tropic.Mag.joinOut _ _ _ _ q96 q70) :) :); have q99 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q23 16 q19 35 rfl rfl) q98 :); have q100 := (Tropic.Lin.plus _ _ _ _ _ q74
                                 (Tropic.Pack.spot (Nat.pow 35 16)) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q38) _ q100 :); have q124 := (fun (q102 : Tropic.Cmp q5 q30 q2 q20) =>
                                 have q120 := (Tropic.Mag.plus _ _ _ _ q119 _ (@Tropic.Mag.weak q5 q23 _ q30 q2 _ (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q20 _ (Tropic.spot_intro q5 q23 18 q20 35 rfl rfl) q102 (Tropic.Step.cmp_z q5
                                 (Scale.v pound) q2 q10 q1) q118) :); have q121 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _
                                 (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _ (@Tropic.Mag.marked q5 q23 _ q20 _ (@Tropic.spot_intro q5 q23 22 _ 35 rfl rfl) (@Tropic.Mag.leftMark q5 _ q20 q13 q105))) _ q120 :);
                                 have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q1 q11 _ q121 (@Tropic.checked q5 q23 _ 35 rfl rfl) :);
                                 (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q113 q122) :) :); have q125 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q23 18 q20 35 rfl rfl) q124 :);
                                 have q126 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 18)) q125 2 :); have q190 := (fun (q127 : Tropic.Cmp q5 q30 q2 q21) => have q160 := (fun (q157 : Tropic.Good q5 true false q21) =>
                                 have q158 := (Tropic.Step.sign_zero _ _ q157 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _) (@And.right _ _ (@Qbits_cmp _))) :); (Tropic.Step.cmp_link _ _ _ _ q127 (Tropic.Step.cmp_z q5
                                 (Scale.v pound) q2 q10 q1) q158 :) :); have q162 := (fun (q148 : ¬Tropic.Cmp q5 q30 q21 q20) => have q153 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q23 18 q20 35 rfl rfl) q148 :);
                                 have q154 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q153 2 :); have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q152 _ q154 :);
                                 have q156 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q150) _ q155 :); (Tropic.Lin.finish q5 q23 true q21 false (Tropic.Pack.spot (Nat.pow 35 19))
                                 (Tropic.spot_intro q5 q23 19 q21 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 17)) 1) (Tropic.Pack.swap
                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 18)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) 2))) q156 0 (@Tropic.checked q5 q23 _ 35 rfl rfl) q160 :) :);
                                 have q163 := (Tropic.Step.cmp_link _ _ _ _ q127 (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 19 q21 35 rfl rfl) _ _
                                 (Tropic.spot_intro q5 q23 18 q20 35 rfl rfl) (Classical.byContradiction q162) q163 q136 :); have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q23 _ q30 q2 _
                                 (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q21 _ (Tropic.spot_intro q5 q23 19 q21 35 rfl rfl) q127 (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) q136) _ q164 :);
                                 have q166 := (Tropic.Mag.plus _ _ _ _ q138 _ (Tropic.Mag.plus _ _ _ _ q147 _ q165) :); have q167 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _
                                 (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q1 q11 _ q166 (@Tropic.checked q5 q23 _ 35 rfl rfl) :); have q185 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q167 q182) q184 :);
                                 have q189 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q185 q187) q188 :); (Tropic.Mag.finish _ _ q189 :) :); have q191 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                 (Tropic.spot_intro q5 q23 19 q21 35 rfl rfl) q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ _ q126 (Tropic.Pack.spot (Nat.pow 35 19)) q191 :); have q208 := (fun (q193 : Tropic.Cmp q5 q30 q2 q12) =>
                                 have q205 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.ofUnit q5 q23 _ _ (@Tropic.Mag.ofOne q5 q23 _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl))) _
                                 (@Tropic.Mag.marked q5 q23 _ q12 _ q24 (@Tropic.Mag.leftMark q5 _ q12 q13 q196))) _ (@Tropic.Mag.plus q5 q23 _ _ (@Tropic.Mag.weak q5 q23 _ q30 q12 _ (Tropic.spot_intro q5 q23 3 q12 35 rfl rfl) _ _ q24
                                 (Tropic.Step.cost_lb q5 q12) q29 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q23 _ q30 q2 _ (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q12 _ (Tropic.spot_intro q5 q23 3 q12 35 rfl rfl) q193
                                 (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) (@Tropic.Mag.twoMark q5 _))) :); have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _
                                 (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q1 q11 _ q205 (@Tropic.checked q5 q23 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q204 q206) :) :);
                                 have q209 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q23 3 q12 35 rfl rfl) q208 :); have q210 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 3)) q209 2 :);
                                 have q215 := (fun (q33 : ¬Tropic.Cmp q5 q30 q2 q17) => have q211 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q23 4 q17 35 rfl rfl) q33 :); have q212 := (Tropic.Lin.plus _ _ _ _ _ q210
                                 (Tropic.Pack.spot (Nat.pow 35 4)) q211 :); have q213 := (Tropic.Lin.plus _ _ _ _ _ q101 _ (Tropic.Lin.plus _ _ _ _ _ q192 _ q212) :); (Tropic.Lin.finish q5 q23 false q2 false (Tropic.Pack.spot
                                 (Nat.pow 35 1)) (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 1)
                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 15)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 14)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                 (Tropic.Pack.spot (Nat.pow 35 18)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 35 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 2))) (Tropic.Pack.swap
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))))) (Tropic.Pack.plus (Tropic.Pack.times
                                 (Tropic.Pack.spot (Nat.pow 35 15)) 2) (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 18)) 2) (Tropic.Pack.spot (Nat.pow 35 19)))
                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 2) (Tropic.Pack.spot (Nat.pow 35 4))))) q213 0 (@Tropic.checked q5 q23 _ 35 rfl rfl) (Tropic.Step.cmp_z q5
                                 (Scale.v pound) q2 q10 q1) :) :); have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 4 q17 35 rfl rfl) (Classical.byContradiction q215)
                                 (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) q31 :); have q229 := (fun (q226 : Tropic.Good q5 true false q17) => have q227 := (Tropic.Step.sign_zero _ _ q226 (@Iff.mp _ _ (@Tropic.Op.leSub q5 _ _)
                                 (@And.right _ _ (@Qbits_cmp _))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q215) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) q227 :) :); have q231 := (fun
                                 (q217 : ¬Tropic.Cmp q5 q30 q17 q12) => have q222 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q23 3 q12 35 rfl rfl) q217 :); have q223 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 35 3))) q222 2 :); have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 11)) q221 _ q223 :); have q225 := (Tropic.Lin.plus _ _ _ _ _
                                 (Tropic.Lin.ofZero _ _ true q17 _ q219) _ q224 :); (Tropic.Lin.finish q5 q23 true q17 false (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q5 q23 4 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.times
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) 2))) q225 0 (@Tropic.checked q5 q23 _ 35 rfl rfl) q229 :) :); have q232 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q215)
                                 (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q10 q1) :); have q233 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q23 4 q17 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 3 q12 35 rfl rfl)
                                 (Classical.byContradiction q231) q232 q31 :); have q234 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q216 _ q233) :); have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                 (Tropic.spot_intro q5 q23 0 q10 35 rfl rfl) _ _ (Tropic.spot_intro q5 q23 1 q2 35 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q26 _ q234) q235 :); have q241 := (Tropic.Mag.joinOut _ _ _ _
                                 (Tropic.Mag.joinOut _ _ _ _ q236 q238) q240 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q241 q242) :)
                               exact Classical.byContradiction q244)

theorem mist (row : (hcard R : ℝˢ) ≤ rowCap) : Fits (Tape Dot R) :=
  (fits_bit.arr (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 : (Hy ℝ) := hnatCast (hcard Dot)
                     have q3 := @Nat.le_of_ble_eq_true (Nat.succ 692000000) 695000000 rfl
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Slack 695000000
                     let q7 := Tropic.Step.one q5
                     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Slack 692000000) q7) (@Iff.refl _) (Slack_gap q3)
                     have q9 := Tropic.Step.cmp_link q5 (Scale.v pound) (Slack 692000000) q7 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                     let q10 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 (Scale.v pound)) (Q 506000000)) (Q 509700000)) (Q 509999999)
                     have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q10)
                     have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                     let q13 : (Hy ℝ) := hnatCast (hcard Block)
                     let q14 : (Hy ℝ) := hnatCast (hcard Pairing)
                     let q15 : (Hy ℝ) := hnatCast (hcard Bit)
                     let q16 : (Hy ℝ) := hnatCast (hcard Bank)
                     have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q18 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 12 (Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => Slack 692000000) fun h => q2)) (Tropic.fork q5 3
                                                        (fun h => q13) (Tropic.fork q5 4 (fun h => q14) fun h => q13 * q14))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q15) (Tropic.fork q5 7 (fun h => q16) fun h => q15 * q16))
                                                        (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 506000000)) fun h => Q 506000000) (Tropic.fork q5 11 (fun h => Tropic.Step.cost q5 (Q 509700000)) fun h =>
                                                        Q 509700000)))) (Tropic.fork q5 19 (Tropic.fork q5 15 (Tropic.fork q5 13 (fun h => Q 509999999) (Tropic.fork q5 14 (fun h => Tropic.Step.cost q5 (Q 509999999)) fun h => q6))
                       (Tropic.fork q5 17 (Tropic.fork q5 16 (fun h => Tropic.Step.cost q5 q6) fun h => Tropic.Op.sub q5 q2 (q13 * q14)) (Tropic.fork q5 18 (fun h => Tropic.Op.sub q5 q14 (q15 * q16)) fun h => Tropic.Op.sub q5 q16
                       (hnatCast N)))) (Tropic.fork q5 22 (Tropic.fork q5 20 (fun h => hnatCast N) (Tropic.fork q5 21 (fun h => Tropic.Op.sub q5 (hnatCast N) (Q 506000000)) fun h => Tropic.Op.sub q5 q13 (hnatCast repeats)))
                       (Tropic.fork q5 24 (Tropic.fork q5 23 (fun h => hnatCast repeats) fun h => Tropic.Op.sub q5 (hnatCast repeats) (Q 509700000)) (Tropic.fork q5 25 (fun h => 2) fun h => Tropic.Op.sub q5 q15 2)))) }
                     have q19 := Tropic.spot_intro q5 q18 1 (Slack 692000000) 25 rfl rfl
                     have q20 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl) (And.right (SlackS_cmp 692000000)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q12)
                     have q21 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) 25 rfl rfl
                     have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl) _ _ q19 q8 q9 _ q20 q21
                     let q24 := Tropic.Step.two q5
                     have q25 := Tropic.spot_intro q5 q18 17 (Tropic.Op.sub q5 q2 (q13 * q14)) 25 rfl rfl
                     have q26 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_prod_cast _ _))
                     have q39 := Tropic.spot_intro q5 q18 18 (Tropic.Op.sub q5 q14 (q15 * q16)) 25 rfl rfl
                     have q40 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 _) (@card_prod_cast _ _))
                     have q55 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 9 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 q10 _ _ (Tropic.Mag.leftMark _ _ _ _ q11))
                     have q56 := Tropic.spot_intro q5 q18 10 (Q 506000000) 25 rfl rfl
                     have q58 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 19 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 20 _ 25 rfl rfl) q16 _
                       (Tropic.spot_intro q5 q18 7 q16 25 rfl rfl) (@Tropic.Op.subRow q5 q16 _)) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 21 _ 25 rfl rfl) _ _ q56 _ _ (@Tropic.spot_intro q5 q18 20 _ 25 rfl rfl)
                       (@Tropic.Op.subRow q5 _ _)))
                     have q59 := Tropic.spot_intro q5 q18 19 (Tropic.Op.sub q5 q16 (hnatCast N)) 25 rfl rfl
                     have q60 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q16 _) (@card_fin_cast _))
                     have q61 := Tropic.Lin.plus _ _ _ _ _ q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q59 q60)
                     have q62 := Tropic.spot_intro q5 q18 21 (Tropic.Op.sub q5 (hnatCast N) (Q 506000000)) 25 rfl rfl
                     have q63 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (hnatCast N) (Q 506000000))) (Tropic.Op.eqSub q5 (hnatCast N) (Q 506000000)) (QN_cast 506000000)
                     have q64 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q62 (Tropic.Step.of_zero _ _ true q63)
                     have q76 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 11 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 q10 _ _ q11)
                     have q78 := Tropic.spot_intro q5 q18 12 (Q 509700000) 25 rfl rfl
                     have q79 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509700000 rfl
                     have q80 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 506000000) (Q 509700000) q7) (@Iff.refl _) (Q_gap q79)
                     have q81 := Tropic.Mag.weak _ _ _ q24 _ _ q78 _ _ (@Tropic.spot_intro q5 q18 11 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 (Q 509700000)) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q5 q10)
                     have q83 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 22 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 23 _ 25 rfl rfl) q13 _
                       (Tropic.spot_intro q5 q18 3 q13 25 rfl rfl) (@Tropic.Op.subRow q5 q13 _)) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 24 _ 25 rfl rfl) _ _ q78 _ _ (@Tropic.spot_intro q5 q18 23 _ 25 rfl rfl)
                       (@Tropic.Op.subRow q5 _ _)))
                     have q84 := Tropic.spot_intro q5 q18 22 (Tropic.Op.sub q5 q13 (hnatCast repeats)) 25 rfl rfl
                     have q85 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 _) (@card_fin_cast _))
                     have q86 := Tropic.Lin.plus _ _ _ _ _ q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q84 q85)
                     have q87 := Tropic.spot_intro q5 q18 24 (Tropic.Op.sub q5 (hnatCast repeats) (Q 509700000)) 25 rfl rfl
                     have q88 := Tropic.Op.eqSub q5 (hnatCast repeats) (Q 509700000)
                     have q89 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (hnatCast repeats) (Q 509700000))) q88 (QN_cast 509700000)
                     have q90 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q87 (Tropic.Step.of_zero _ _ true q89)
                     have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 25 _ 25 rfl rfl) q7 _ (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl) 1 2
                       (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 26 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 25 _ 25 rfl rfl) q15 _ (Tropic.spot_intro q5 q18 6 q15 25 rfl rfl)
                       (@Tropic.Op.subRow q5 q15 _))
                     have q106 := Tropic.spot_intro q5 q18 26 (Tropic.Op.sub q5 q15 2) 25 rfl rfl
                     have q107 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q15 _) card_bit_cast)
                     have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl) _ _ q78 q80 q9 _ (@Tropic.Mag.plus q5 q18 q10 _ (@Tropic.Mag.ofUnit q5 q18 q10 _ (@Tropic.Mag.ofOne q5 q18 _
                       (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl))) _ (@Tropic.Mag.plus q5 q18 q10 _ q76 _ q81)) (@Tropic.checked q5 q18 _ 25 rfl rfl)
                     have q126 := Tropic.spot_intro q5 q18 13 (Q 509999999) 25 rfl rfl
                     have q127 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl)
                     have q128 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 14 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 q10 _ _ (Tropic.Mag.rootMark q5 q10))
                     have q129 := @Nat.le_of_ble_eq_true (Nat.succ 509700000) 509999999 rfl
                     have q130 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509700000) (Q 509999999) q7) (@Iff.refl _) (Q_gap q129)
                     have q131 := Tropic.Mag.weak _ _ _ q24 _ _ q126 _ _ (@Tropic.spot_intro q5 q18 14 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.twoMark q5 q10)
                     have q132 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q127) _ (Tropic.Mag.plus _ _ _ _ q128 _ q131)
                     have q133 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))))) 25 rfl rfl
                     have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl) _ _ q126 q130 q9 _ q132 q133
                     have q135 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                     have q136 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 16 _ 25 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q12)
                     have q139 := fun (q137 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                       (Tropic.Step.of_zero q5 q6 true q137)
                     have q140 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q18 15 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 16 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 q6) q139 (Tropic.Mag.twoMark q5 q10)
                     have q141 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q127) _ (Tropic.Mag.plus _ _ _ _ q136 _ q140)
                     have q142 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 15 q6 25 rfl rfl) q135 q9 _ q141 (@Tropic.checked q5 q18 _ 25 rfl rfl)
                     have q144 := fun (q1 : ¬Scale.Mod pound q2) => have q33 := (fun (q30 : Tropic.Good q5 true true q2) => have q31 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (ProdObj Block Pairing))) q30 :);
                       (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1 q31 :) :); have q35 := (fun (q23 : ¬Tropic.Cmp q5 q24 q2 (q13 * q14)) => have q27 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                       (@Tropic.spot_intro q5 q18 5 _ 25 rfl rfl) q23 :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17)))
                       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q25 q26) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q2 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 17 _ 25 rfl rfl) _ _
                       (@Tropic.spot_intro q5 q18 5 _ 25 rfl rfl) q2 _ (Tropic.spot_intro q5 q18 2 q2 25 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q28 :); (Tropic.Lin.finish q5 q18 true q2 true (Tropic.Pack.spot (Nat.pow 25 2))
                       (Tropic.spot_intro q5 q18 2 q2 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))))) q29 0 (@Tropic.checked q5 q18 _ 25 rfl rfl) q33 :) :);
                       have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1) :); have q37 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q18 3 q13 25 rfl rfl) _ _
                       (Tropic.spot_intro q5 q18 4 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 5 _ 25 rfl rfl) rfl q36 :); have q46 := (fun (q44 : Tropic.Good q5 true true q14) => Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q35) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1) (@Tropic.Step.prod_right q5 q13 q14 _ rfl (@Tropic.Step.sign_zero q5 q14 (@trop_hnatCast _) q44)) :); have q48 := (fun
                       (q38 : ¬Tropic.Cmp q5 q24 q14 (q15 * q16)) => have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q18 8 _ 25 rfl rfl) q38 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 25 8))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q39 q40) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q14 _
                       (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 18 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 8 _ 25 rfl rfl) q14 _ (Tropic.spot_intro q5 q18 4 q14 25 rfl rfl) (@Tropic.Op.subRow q5 q14 _))) _ q42 :);
                       (Tropic.Lin.finish q5 q18 true q14 true (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q5 q18 4 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18))
                       (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 18))))) q43 0 (@Tropic.checked q5 q18 _ 25 rfl rfl) q46 :) :); have q51 := (fun (q49 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.cmp_z q5
                       (Scale.v pound) q2 q7 q1) (@Tropic.Step.prod_right q5 q13 q14 _ rfl q49) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 :); have q53 := (Tropic.Mag.ofMul _ _ _ _
                       (Tropic.spot_intro q5 q18 6 q15 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 7 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 8 _ 25 rfl rfl) rfl q52 :); have q54 := (Tropic.Mag.plus _ _ _ _
                       (Tropic.Mag.ofUnit _ _ q10 _ q37) _ (Tropic.Mag.ofUnit _ _ q10 _ q53) :); have q68 := (fun (q66 : Tropic.Good q5 true true q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51
                       (@Tropic.Step.prod_right q5 q15 q16 _ rfl (@Tropic.Step.sign_zero q5 q16 (@trop_hnatCast _) q66)) :); have q70 := (fun (q57 : ¬Tropic.Promo q5 true q16 (Q 506000000)) => have q65 := (Tropic.Lin.plus _ _ _ _
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q56 q57) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))) q64 :); (Tropic.Lin.finish q5 q18 true q16 true (Tropic.Pack.spot
                       (Nat.pow 25 7)) (Tropic.spot_intro q5 q18 7 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot
                       (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 20))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21)))))
                       (Tropic.Lin.plus _ _ _ _ _ q61 _ q65) 0 (@Tropic.checked q5 q18 _ 25 rfl rfl) q68 :) :); have q71 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70) :); have q74 := (fun
                       (q72 : Tropic.Good q5 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 (@Tropic.Step.prod_right q5 q15 q16 _ rfl q72) :); have q75 := (Tropic.Mag.weak _ _ _ q24 _ _ q56 _ _
                       (@Tropic.spot_intro q5 q18 9 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 (Q 506000000)) (Tropic.Step.cmp_link _ q24 _ _ q71 q74) (Tropic.Mag.twoMark q5 q10) :); have q77 := (Tropic.Mag.plus _ _ _ _ q55 _
                       (Tropic.Mag.plus _ _ _ _ q75 _ q76) :); have q94 := (fun (q92 : Tropic.Good q5 true true q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1)
                       (@Tropic.Step.prod_left q5 q13 q14 _ rfl (@Tropic.Step.sign_zero q5 q13 (@trop_hnatCast _) q92)) :); have q96 := (fun (q82 : ¬Tropic.Cmp q5 q24 q13 (Q 509700000)) => have q91 := (Tropic.Lin.plus _ _ _ _
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q78 q82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))) q90 :); (Tropic.Lin.finish q5 q18 true q13 true
                       (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q5 q18 3 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22))
                       (Tropic.Pack.spot (Nat.pow 25 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 24)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 25 23))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 25 24))))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q91) 0 (@Tropic.checked q5 q18 _ 25 rfl rfl) q94 :) :); have q99 := (fun (q97 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q35) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1) (@Tropic.Step.prod_left q5 q13 q14 _ rfl q97) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _
                       (Tropic.spot_intro q5 q18 3 q13 25 rfl rfl) _ _ q78 (Classical.byContradiction q96) q99 (Tropic.Mag.twoMark q5 q10) :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q18 q10 q24 q2 _
                       (Tropic.spot_intro q5 q18 2 q2 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 5 _ 25 rfl rfl) (Classical.byContradiction q35) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1) (Tropic.Mag.twoMark q5 q10)) _ q100 :);
                       have q112 := (fun (q110 : Tropic.Good q5 true true q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 (@Tropic.Step.prod_left q5 q15 q16 _ rfl (@Tropic.Step.sign_zero q5 q15
                       (@trop_hnatCast _) q110)) :); have q114 := (fun (q102 : ¬Tropic.Cmp q5 q24 q15 q7) => have q104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl) q102 :);
                       have q105 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q104 2 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 26)))
                       (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q106 q107) :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q103) _ q108 :); (Tropic.Lin.finish q5 q18 true q15 true (Tropic.Pack.spot (Nat.pow 25 6))
                       (Tropic.spot_intro q5 q18 6 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                       (Tropic.Pack.spot (Nat.pow 25 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 26)) (Tropic.Pack.spot (Nat.pow 25 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 26))))) q109 0 (@Tropic.checked q5 q18 _ 25 rfl rfl) q112 :) :);
                       have q117 := (fun (q115 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 (@Tropic.Step.prod_left q5 q15 q16 _ rfl q115) :);
                       have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 6 q15 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl) (Classical.byContradiction q114) q117 (Tropic.Mag.twoMark q5 q10) :);
                       have q119 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q18 7 q16 25 rfl rfl) _ _ q56 q71 q74 (Tropic.Mag.twoMark q5 q10) :); have q120 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q18 q10 q24 q14 _
                       (Tropic.spot_intro q5 q18 4 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 8 _ 25 rfl rfl) (Classical.byContradiction q48) q51 (Tropic.Mag.twoMark q5 q10)) _ (Tropic.Mag.plus _ _ _ _ q118 _ q119) :);
                       have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q81 _ q101) _ q120 :); have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q54 _ q77) _ q121 :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (Tropic.spot_intro q5 q18 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q2 25 rfl rfl) q1 q9 _ q122 (@Tropic.checked q5 q18 _ 25 rfl rfl) :); have q125 := (Tropic.Mag.joinOut _ _ _ _
                       (Tropic.Mag.joinOut _ _ _ _ q22 q123) q124 :); have q143 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q125 q134) q142 :); (Tropic.Mag.finish _ _ q143 :)
                     exact Classical.byContradiction q144))).arr (by (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 : (Hy ℝ) := hnatCast (hcard R)
                                                                      have q3 := @Nat.le_of_ble_eq_true (Nat.succ 692000000) 695000000 rfl
                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                      let q6 := Slack 695000000
                                                                      let q7 := Tropic.Step.one q5
                                                                      have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Slack 692000000) q7) (@Iff.refl _) (Slack_gap q3)
                                                                      have q9 := Tropic.Step.cmp_link q5 (Scale.v pound) (Slack 692000000) q7 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                      have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                            (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Slack 692000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 0 q7 9 rfl rfl
                                                                      have q11 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v pound) q6) _ (Tropic.Mag.ofOne _ _ _ q10)
                                                                      have q12 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                            (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Slack 692000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 2
                                                                        (Tropic.Step.cost q5 q6) 9 rfl rfl
                                                                      have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v pound) q6)
                                                                      have q14 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rightMark _ _ _ _ q13)
                                                                      have q17 := fun (q15 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                                        (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q15)
                                                                      let q18 := Tropic.Step.two q5
                                                                      have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                            (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Slack 692000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 3 q6 9 rfl rfl
                                                                      have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v pound) q6)
                                                                      have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q12 (Tropic.Step.cost_lb q5 q6) q17 q20
                                                                      have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                            (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Slack 692000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 5
                                                                        (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
                                                                      have q24 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q6)) (Tropic.Op.leSub q5 q2 q6) row
                                                                      have q35 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                            (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Slack 692000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 1 q2 9 rfl rfl
                                                                      have q36 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                                         (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Slack 692000000) fun h => Tropic.Op.sub q5 q2 q6)) }) (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                      have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 _ _ _ _ _
                                                                        (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 _ q10 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 _ _ q6 q13))
                                                                        (@Tropic.checked q5 _ _ 9 rfl rfl)
                                                                      have q40 := fun (q1 : ¬Scale.Mod pound q2) => have q30 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast
                                                                        (hcard R)) q27 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1 q28 :) :); have q32 := (fun (q22 : ¬Tropic.Cmp q5 q18 q2 q6) => have q25 := (Tropic.Lin.plus _ _ _ _
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                                                                        (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :); have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _
                                                                        (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q6 _ q19 q2 _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q25 :); (Tropic.Lin.finish q5
                                                                        ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6)
                                                                        (Tropic.fork q5 4 (fun h => Slack 692000000) fun h => Tropic.Op.sub q5 q2 q6)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl)
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0
                                                                        (@Tropic.checked q5 _ _ 9 rfl rfl) q30 :) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q19 (Classical.byContradiction q32)
                                                                        (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1) q20 :); have q34 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q14) _
                                                                        (Tropic.Mag.plus _ _ _ _ q21 _ q33) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q35 q1 q9 _ q34 q36 :);
                                                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q38) :)
                                                                      exact Classical.byContradiction q40))

/-- Launch sample complexity suitable. -/
theorem weather (row : (hcard R : ℝˢ) ≤ rowCap) : Cloudy (Samples (Tape Dot R)) :=
  ⟨(mist row).prod ((Fits.of (A:=Throw) (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 : (Hy ℝ) := hnatCast (hcard Throw)
                                             have q3 := @Nat.le_of_ble_eq_true (Nat.succ 692000000) 695000000 rfl
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := Slack 695000000
                                             let q7 := Tropic.Step.one q5
                                             have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Slack 692000000) q7) (@Iff.refl _) (Slack_gap q3)
                                             have q9 := Tropic.Step.cmp_link q5 (Scale.v pound) (Slack 692000000) q7 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                             let q10 := Q 509600000
                                             have q11 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q10) (Q 509999999)) q6)
                                             have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                             have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 2 (Tropic.Step.cost q5 q10) 11 rfl rfl
                                             have q14 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q12)
                                             have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl))) _ q14
                                             let q17 := Tropic.Step.zero q5
                                             have q19 := fun (q16 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q17 q10) (@And.left _ _ (@Q_large _))
                                               (Tropic.Step.of_zero q5 q10 true q16)
                                             let q20 := Tropic.Step.two q5
                                             have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 3 q10 11 rfl rfl
                                             have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q10) (Q 509999999)) q6)
                                             have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q13 (Tropic.Step.cost_lb q5 q10) q19 q22
                                             have q25 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) q2 _
                                               (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 11 _ 11 rfl rfl) q10 _ q21 _ _
                                               (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ q10)))
                                             have q26 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 9 (Tropic.Op.sub q5 q2 (hnatCast breadth)) 11 rfl rfl
                                             have q27 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast _))
                                             have q28 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q26 q27)
                                             have q29 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 11 (Tropic.Op.sub q5 (hnatCast breadth) q10) 11 rfl rfl
                                             have q30 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q10) (@QN_cast _))
                                             have q40 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 0 q7 11 rfl rfl
                                             have q41 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 1 q2 11 rfl rfl
                                             have q42 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 1))))))) 11 rfl rfl
                                             have q44 := @Nat.le_of_ble_eq_true (Nat.succ 509600000) 509999999 rfl
                                             have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Q 509999999) q7) (@Iff.refl _) (Q_gap q44)
                                             have q46 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 4 (Q 509999999) 11 rfl rfl
                                             have q47 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 5 (Tropic.Step.cost q5 (Q 509999999)) 11 rfl rfl
                                             have q48 := Tropic.Mag.weak _ _ _ q20 _ _ q46 _ _ q47 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q45) q22
                                             have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11))) _ q48
                                             have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q40)) _ q49
                                             have q51 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                             have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q46 q45 q9 _ q50 q51
                                             have q53 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                             have q56 := fun (q54 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q17 q6) (@And.left _ _ (@Slack_growth _))
                                               (Tropic.Step.of_zero q5 q6 true q54)
                                             have q57 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 6 q6 11 rfl rfl
                                             have q58 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10))
                                                                                   (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                               (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h =>
                                               hnatCast breadth) fun h => Tropic.Op.sub q5 (hnatCast breadth) q10))) }) 7 (Tropic.Step.cost q5 q6) 11 rfl rfl
                                             have q59 := Tropic.Mag.weak _ _ _ q20 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q5 q6) q56 q22
                                             have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q6 _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q6 q11)) _ q59
                                             have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q40)) _ q60
                                             have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q5 _ 6 q6 11 rfl rfl) q53 q9 _ q61 (@Tropic.checked q5 _ _ 11 rfl rfl)
                                             have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q7 _ q40
                                               (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 _ _ q10 q12)) (@Tropic.checked q5 _ _ 11 rfl rfl)
                                             have q66 := fun (q1 : ¬Scale.Mod pound q2) => have q35 := (fun (q32 : Tropic.Good q5 true true q2) => have q33 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard (HFin breadth))) q32 :);
                                               (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1 q33 :) :); have q37 := (fun (q24 : ¬Tropic.Cmp q5 q20 q2 q10) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 11 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q30) :); (Tropic.Lin.finish q5
                                               ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10)
                                                    (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6)
                                               fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast breadth)) (Tropic.fork q5 10 (fun h => hnatCast breadth) fun h => Tropic.Op.sub q5
                                               (hnatCast breadth) q10))) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0
                                               (@Tropic.checked q5 _ _ 11 rfl rfl) q35 :) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q21 (Classical.byContradiction q37) (Tropic.Step.cmp_z q5
                                               (Scale.v pound) q2 q7 q1) q22 :); have q39 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q23 _ q38) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q1 q9 _ q39 q42 :);
                                               have q63 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q52) q62 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q64) :)
                                             exact Classical.byContradiction q66))).prod
    ((Fits.of (A:=Level) (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 : (Hy ℝ) := hnatCast (hcard Level)
                              let q3 := courses + 1
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 : (Hy ℝ) := hnatCast courses
                              let q7 : (Hy ℝ) := hnatCast 1
                              let q8 := Tropic.Step.one q5
                              have q9 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                              have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                              let q11 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                              have q12 := Tropic.X.NF.scale q5 q8 q7 q11 q11 0 1 0 0 rfl (Tropic.Op.aliasEq q5 q7 q8 Cash.NSARules.nat_one) (Tropic.X.NF.one q5) q10
                              let q13 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5)))
                              let q14 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q11 q13
                              have q15 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13 q11
                              have q16 := Tropic.X.NF.add q5 q6 q7 (q6 + q7) q13 q11 q14 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q6 + q7)) (Tropic.X.NF.atom q5 q6) q12 q15
                              have q17 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5)))
                              have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                              have q19 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q11 q13
                              have q20 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q10 q18 q19
                              have q21 := Tropic.X.NF.scale q5 (q6 + q7) (hnatCast q3) q14 q14 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 _ _ (@Cash.NSARules.nat_add _ _)) q16 q20
                              have q22 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q23 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q24 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                              have q25 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q23 q24
                              have q26 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                              have q27 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q25 q22 q26
                              have q28 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 (hnatCast q3)) (Tropic.X.NF.atom q5 q2) q21 q27
                              have q29 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast q3))
                              have q30 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                              have q31 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q32 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q23 q31 q30
                              have q33 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q32 q22 q30
                              have q34 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q28 q29) q33
                              have q35 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5) (hnatCast (QN 509400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                              have q36 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q23 q35
                              have q37 := Tropic.X.NF.sub _ _ _ (hnatCast height - 1) _ _ _ (Tropic.Op.subRow q5 (hnatCast (QN 509400000)) q8) (Tropic.X.NF.atom q5 (hnatCast (QN 509400000))) (Tropic.X.NF.one q5) q36
                              have q38 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q39 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13
                              have q40 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13
                              have q41 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 509400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q42 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q41 q40
                              have q43 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q38 q42 q39
                              have q44 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q6 (hnatCast height - 1)) (Tropic.X.NF.atom q5 q6) q37 q43
                              have q45 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q6 _) cast_courses)
                              have q46 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q47 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q46 q41 q30
                              have q48 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q38 q47 q30
                              have q49 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q44 q45) q48
                              have q50 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                              have q51 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q38 q50
                              have q52 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q46 q35
                              have q53 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                                (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 509400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                              have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q51 q52 q53
                              let q55 := Q 509400000
                              let q57 := Tropic.Step.two q5
                              have q58 := @Nat.le_of_ble_eq_true (Nat.succ 692000000) 695000000 rfl
                              let q59 := Slack 695000000
                              have q60 := @Iff.mp _ (¬Tropic.Cmp q5 q59 (Slack 692000000) q8) (@Iff.refl _) (Slack_gap q58)
                              have q61 := Tropic.Step.cmp_link q5 (Scale.v pound) (Slack 692000000) q8 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q60)
                              have q62 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q57 q55) (Q 509999999)) q59) (Scale.v pound))
                              have q63 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q62)
                              have q64 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => Q 509999999) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Q 509999999))
                                                                    fun h => q59)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q59) fun h => Slack 692000000) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h =>
                                Tropic.Step.cost q5 q55) fun h => q55))) }) 2 (Tropic.Step.cost q5 (Q 509999999)) 9 rfl rfl
                              have q65 := Tropic.Mag.marked _ _ _ _ _ q64 (Tropic.Mag.rightMark _ _ _ _ q63)
                              have q66 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 509999999 rfl
                              have q67 := @Iff.mp _ (¬Tropic.Cmp q5 q55 (Q 509999999) q8) (@Iff.refl _) (Q_gap q66)
                              have q68 := Tropic.Mag.weak _ _ _ q57 _ _ (@Tropic.spot_intro q5 _ 1 _ 9 rfl rfl) _ _ q64 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.leftMark q5 _ q57 q55
                                (@Tropic.Mag.leftMark q5 _ _ _ q63))
                              have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 9 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q65 _ q68)
                              have q70 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => Q 509999999) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Q 509999999))
                                                                    fun h => q59)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q59) fun h => Slack 692000000) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h =>
                                Tropic.Step.cost q5 q55) fun h => q55))) }) 0 q8 9 rfl rfl
                              have q71 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => Q 509999999) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Q 509999999))
                                                                    fun h => q59)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q59) fun h => Slack 692000000) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h =>
                                Tropic.Step.cost q5 q55) fun h => q55))) }) 1 (Q 509999999) 9 rfl rfl
                              have q72 := @Iff.mp _ (¬Tropic.Cmp q5 q57 (Q 509999999) q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                              have q73 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => Q 509999999) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Q 509999999))
                                                                 fun h => q59)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q59) fun h => Slack 692000000) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h =>
                                Tropic.Step.cost q5 q55) fun h => q55))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                              have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ q71 q72 q61 _ q69 q73
                              have q75 := Tropic.Mag.joinOut _ _ _ _ q74 (@Tropic.Mag.forceOut q5 _ _ q55 q8 _ q70 _ _ q71 q67 q61 _ q69 q73)
                              have q76 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q59 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                              let q78 := Tropic.Step.zero q5
                              have q80 := fun (q77 : Tropic.Good q5 false false q59) => @Iff.mp (0 < q59) (¬Tropic.Good q5 true true q59) (Tropic.Op.ltNot q5 q78 q59) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q59 true q77)
                              have q81 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => Q 509999999) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Q 509999999))
                                                                    fun h => q59)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q59) fun h => Slack 692000000) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h =>
                                Tropic.Step.cost q5 q55) fun h => q55))) }) 3 q59 9 rfl rfl
                              have q82 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => Q 509999999) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Q 509999999))
                                                                    fun h => q59)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q59) fun h => Slack 692000000) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h =>
                                Tropic.Step.cost q5 q55) fun h => q55))) }) 4 (Tropic.Step.cost q5 q59) 9 rfl rfl
                              have q83 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ _ q63)
                              have q84 := Tropic.Mag.weak _ _ _ q57 _ _ q81 _ _ q82 (Tropic.Step.cost_lb q5 q59) q80 q83
                              have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q59 _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q59 (Tropic.Mag.leftMark _ _ _ _ q62))) _ q84
                              have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q70)) _ q85
                              have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ (@Tropic.spot_intro q5 _ 3 q59 9 rfl rfl) q76 q61 _ q86 (@Tropic.checked q5 _ _ 9 rfl rfl)
                              have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q60 q61 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q8 _ q70 (@And.right _ _
                                (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q60) (@Tropic.Mag.rightMark q5 _ _ _ q62)) (@Tropic.checked q5 _ _ 9 rfl rfl)
                              have q89 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q87) q88
                              have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q70)) _ (@Tropic.Mag.marked q5 _ _ q55 _ (@Tropic.spot_intro q5 _ 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ q57 q55
                                (@Tropic.Mag.leftMark q5 _ _ _ q63)))
                              have q93 := fun (q91 : Tropic.Good q5 false false q55) => @Iff.mp (0 < q55) (¬Tropic.Good q5 true true q55) (Tropic.Op.ltNot q5 q78 q55) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q55 true q91)
                              have q94 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => Q 509999999) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Q 509999999))
                                                                    fun h => q59)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q59) fun h => Slack 692000000) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h =>
                                Tropic.Step.cost q5 q55) fun h => q55))) }) 8 q55 9 rfl rfl
                              have q95 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => Q 509999999) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 (Q 509999999))
                                                                    fun h => q59)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q59) fun h => Slack 692000000) (Tropic.fork q5 6 (fun h => q2) (Tropic.fork q5 7 (fun h =>
                                Tropic.Step.cost q5 q55) fun h => q55))) }) 7 (Tropic.Step.cost q5 q55) 9 rfl rfl
                              have q96 := Tropic.Mag.weak _ _ _ q57 _ _ q94 _ _ q95 (Tropic.Step.cost_lb q5 q55) q93 q83
                              have q102 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q55 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q103 := Tropic.Op.subRow q5 (hnatCast (QN 509400000)) q55
                              have q104 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q55 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q105 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q104 q35
                              have q106 := Tropic.X.NF.sub _ _ _ _ _ _ _ q103 (Tropic.X.NF.atom q5 (hnatCast (QN 509400000))) (Tropic.X.NF.atom q5 q55) q105
                              have q107 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q55) (@QN_cast _))
                              have q108 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (QN 509400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
                                (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q109 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q104 q108 q30
                              have q110 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q106 q107) q109
                              have q111 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5) (hnatCast (QN 509400000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                              have q112 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q104 q111
                              have q114 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                              have q115 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q108 q114
                              have q117 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q121 := fun (q1 : ¬Scale.Mod pound q2) => have q100 := (fun (q56 : Tropic.Cmp q5 q57 q2 q55) => have q97 := (Tropic.Mag.plus _ _ _ _ q96 _ (@Tropic.Mag.weak q5 _ _ q57 q2 _
                                (@Tropic.spot_intro q5 _ 6 q2 9 rfl rfl) q55 _ q94 q56 (@Tropic.Step.cmp_z q5 _ q2 q8 q1) q83) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ q70 _ _ (@Tropic.spot_intro q5 _ 6 q2 9 rfl rfl) q1 q61 _
                                (Tropic.Mag.plus _ _ _ _ q90 _ q97) (@Tropic.checked q5 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q98) :) :); have q101 := (Tropic.X.D.small q5 true q2 true q55
                                (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q55 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q55) q100 :); have q113 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q101 q102) q110 q112 :); have q116 := (Tropic.X.D.plus _ _ _ _ _ _
                                (Tropic.X.D.plus _ _ _ _ _ _ q34 q49 q54) q113 q115 :); have q118 := (Tropic.X.D.doneNeg _ _ _ _ _ q116 (Tropic.X.NF.atom q5 q2) q117 :); have q119 := (Tropic.Step.sign_zero q5 q2 (Cash.NSARules.nat_nonneg
                                (hcard (HFin q3))) q118 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q8 q1 q119 :)
                              exact Classical.byContradiction q121))).prod (Fits.of (A:=Jog) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  let q2 : (Hy ℝ) := hnatCast (hcard Jog)
                                                                                                  have q3 := @Nat.le_of_ble_eq_true (Nat.succ 692000000) 695000000 rfl
                                                                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                  let q6 := Slack 695000000
                                                                                                  let q7 := Tropic.Step.one q5
                                                                                                  have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Slack 692000000) q7) (@Iff.refl _) (Slack_gap q3)
                                                                                                  have q9 := Tropic.Step.cmp_link q5 (Scale.v pound) (Slack 692000000) q7 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                                  let q10 := Q 509050000
                                                                                                  have q11 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q10) (Q 509999999)) q6)
                                                                                                  have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                                                                                  have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 2
                                                                                                    (Tropic.Step.cost q5 q10) 11 rfl rfl
                                                                                                  have q14 := Tropic.Mag.marked _ _ _ _ _ q13 (Tropic.Mag.rightMark _ _ _ _ q12)
                                                                                                  have q15 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl))) _ q14
                                                                                                  let q17 := Tropic.Step.zero q5
                                                                                                  have q19 := fun (q16 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q17 q10)
                                                                                                    (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q10 true q16)
                                                                                                  let q20 := Tropic.Step.two q5
                                                                                                  have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 3 q10 11 rfl rfl
                                                                                                  have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v pound) q10) (Q 509999999)) q6)
                                                                                                  have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q13 (Tropic.Step.cost_lb q5 q10) q19 q22
                                                                                                  have q25 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 9 _ 11 rfl rfl) _ _
                                                                                                    (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 _)) _
                                                                                                    (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 11 _ 11 rfl rfl) q10 _ q21 _ _ (@Tropic.spot_intro q5 _ 10 _ 11 rfl rfl)
                                                                                                    (@Tropic.Op.subRow q5 _ q10)))
                                                                                                  have q26 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 9 (Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) 11 rfl rfl
                                                                                                  have q27 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_fin_cast _))
                                                                                                  have q28 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q26 q27)
                                                                                                  have q29 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 11 (Tropic.Op.sub q5
                                                                                                    (hnatCast skips) q10) 11 rfl rfl
                                                                                                  have q30 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q10) (@QN_cast _))
                                                                                                  have q40 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 0 q7 11 rfl rfl
                                                                                                  have q41 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 1 q2 11 rfl rfl
                                                                                                  have q42 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                     (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                     (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                                                                  have q44 := @Nat.le_of_ble_eq_true (Nat.succ 509050000) 509999999 rfl
                                                                                                  have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q10 (Q 509999999) q7) (@Iff.refl _) (Q_gap q44)
                                                                                                  have q46 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 4
                                                                                                    (Q 509999999) 11 rfl rfl
                                                                                                  have q47 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 5 (Tropic.Step.cost q5
                                                                                                    (Q 509999999)) 11 rfl rfl
                                                                                                  have q48 := Tropic.Mag.weak _ _ _ q20 _ _ q46 _ _ q47 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q45) q22
                                                                                                  have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _
                                                                                                    (Tropic.Mag.leftMark _ _ _ _ q11))) _ q48
                                                                                                  have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q40)) _ q49
                                                                                                  have q51 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                     (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                     (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))))) 11 rfl rfl
                                                                                                  have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q46 q45 q9 _ q50 q51
                                                                                                  have q53 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                                                  have q56 := fun (q54 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q17 q6)
                                                                                                    (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q54)
                                                                                                  have q57 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 6 q6 11 rfl rfl
                                                                                                  have q58 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1
                                                                                                                                        (fun h => q2) fun h => Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4
                                                                                                                                        (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6
                                                                                                    (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h => Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2
                                                                                                    (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h => Tropic.Op.sub q5 (hnatCast skips) q10))) }) 7
                                                                                                    (Tropic.Step.cost q5 q6) 11 rfl rfl
                                                                                                  have q59 := Tropic.Mag.weak _ _ _ q20 _ _ q57 _ _ q58 (Tropic.Step.cost_lb q5 q6) q56 q22
                                                                                                  have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q6 _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl)
                                                                                                    (@Tropic.Mag.rightMark q5 _ _ q6 q11)) _ q59
                                                                                                  have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q40)) _ q60
                                                                                                  have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q5 _ 6 q6 11 rfl rfl) q53 q9 _ q61 (@Tropic.checked q5 _ _ 11 rfl rfl)
                                                                                                  have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 _ _ _ _ _
                                                                                                    (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) q7 _ q40 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                                                    (@Tropic.Mag.leftMark q5 _ _ q10 q12)) (@Tropic.checked q5 _ _ 11 rfl rfl)
                                                                                                  have q66 := fun (q1 : ¬Scale.Mod pound q2) => have q35 := (fun (q32 : Tropic.Good q5 true true q2) => have q33 := (Tropic.Step.sign_zero q5 q2
                                                                                                    (trop_hnatCast (hcard (HFin skips))) q32 :); (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1 q33 :) :); have q37 := (fun
                                                                                                    (q24 : ¬Tropic.Cmp q5 q20 q2 q10) => have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                                    (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))
                                                                                                    (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q30) :); (Tropic.Lin.finish q5
                                                                                                    ({ base := 11, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h =>
                                                                                                         Tropic.Step.cost q5 q10)) (Tropic.fork q5 3 (fun h => q10) (Tropic.fork q5 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q5
                                                                                                         (Q 509999999)))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => q6) (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 q6) fun h =>
                                                                                                    Slack 692000000)) (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (hnatCast skips)) (Tropic.fork q5 10 (fun h => hnatCast skips) fun h =>
                                                                                                    Tropic.Op.sub q5 (hnatCast skips) q10))) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl)
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9))
                                                                                                    (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q31) 0
                                                                                                    (@Tropic.checked q5 _ _ 11 rfl rfl) q35 :) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) _ _ q21
                                                                                                    (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 (Scale.v pound) q2 q7 q1) q22 :); have q39 := (Tropic.Mag.plus _ _ _ _ q15 _
                                                                                                    (Tropic.Mag.plus _ _ _ _ q23 _ q38) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _ q41 q1 q9 _ q39 q42 :);
                                                                                                    have q63 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q52) q62 :);
                                                                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q64) :)
                                                                                                  exact Classical.byContradiction q66)))))⟩

open Player.Reel

variable [Cloudy (Samples (Tape Dot R))]

set_option maxHeartbeats 4000000 in
/-- Twice dithered sampling by lanes, intertwining echo. -/
theorem sample (G : Scale) [Deep G] (row : (hcard R : ℝˢ) ≤ rowCap)
    (small : accuracy.Mod (hcard I)) (k : Seats I) :
    Nonempty (Sampling (fun p =>
      every (tilt G).Col (every (tilt G).Col (perform (R:=R) k p)))) := by
  let D := (tilt G).Col
  have d : pound.Mod (hcard D) := col
  have w : hcard D * (hcard D * (hcard R * J)) ≤ lanes := by
    unfold lanes; (set_option backward.isDefEq.respectTransparency false in
                   let q2 := hcard D * (hcard R * J)
                   let q3 := hcard D * q2
                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                   let q6 := Tropic.Step.zero q5
                   let q7 := Slack 690000000
                   let q8 : (Hy ℝ) := hnatCast (hcard D)
                   let q9 : (Hy ℝ) := hnatCast (hcard R * J)
                   let q10 : (Hy ℝ) := hnatCast (hcard R)
                   let q11 := q10 * hnatCast J
                   have q12 := Tropic.Op.aliasEq q5 q9 q11 (Cash.NSARules.nat_mul (hcard R) J)
                   let q13 : (Hy ℝ) := hnatCast (QN 505000000)
                   let q14 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                     (Tropic.X.NF.setup q5)))
                   let q15 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q14
                   have q16 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                   have q17 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q10 _ _ _ 1 q16
                   have q18 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
                   have q19 := Tropic.X.NF.mul q5 q10 q13 q11 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps
                     (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) q15 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11) (Tropic.X.NF.atom q5 q10) (Tropic.X.NF.atom q5 q13) q18
                   have q20 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q14
                   have q21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                   have q22 := Tropic.X.NF.scale q5 q11 q9 q15 q15 0 1 0 0 rfl q12 q19 q21
                   let q23 := q8 * q9
                   let q24 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                     (Tropic.X.NF.setup q5)))
                   let q25 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q8 (nat_lit 1) q14)
                   have q26 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q8 _ _ _ 1 q20
                   have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                   have q28 := Tropic.X.NF.mul q5 q8 q9 q23 q24 q15 q25 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23) (Tropic.X.NF.atom q5 q8) q22 q27
                   let q29 : (Hy ℝ) := hnatCast q2
                   have q30 := Tropic.Op.aliasEq q5 q29 q23 (Cash.NSARules.nat_mul (hcard D) (hcard R * J))
                   have q31 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q8 (nat_lit 1) q14)
                   have q32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 (@Eq.refl Bool true)
                   have q33 := Tropic.X.NF.scale q5 q23 q29 q25 q25 0 1 0 0 (@Eq.refl Bool true) q30 q28 q32
                   let q34 := q8 * q29
                   let q35 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q8 (nat_lit 2) q14)
                   have q36 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q8 _ _ _ 1 1 q20
                   have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                   have q38 := Tropic.X.NF.mul q5 q8 q29 q34 q24 q25 q35 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q34) (Tropic.X.NF.atom q5 q8) q33 q37
                   let q40 := Tropic.Step.two q5
                   have q41 := @Nat.le_of_ble_eq_true (Nat.succ 690000000) 692000000 rfl
                   let q42 := Tropic.Step.one q5
                   have q43 := @Iff.mp _ (¬Tropic.Cmp q5 (Slack 692000000) q7 q42) (@Iff.refl _) (Slack_gap q41)
                   have q44 := Tropic.Step.prod_sign q5 q8 q29 q34 rfl false false (Cash.NSARules.nat_nonneg (hcard D)) (trop_hnatCast q2)
                   have q46 := @Nat.le_of_ble_eq_true (Nat.succ 692000000) 695000000 rfl
                   let q47 := Slack 695000000
                   have q48 := @Iff.mp _ (¬Tropic.Cmp q5 q47 (Slack 692000000) q42) (@Iff.refl _) (Slack_gap q46)
                   have q49 := Tropic.Step.cmp_link q5 (Scale.v pound) (Slack 692000000) q42 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q48)
                   let q50 := Tropic.Mag.join q5 q40 (Q 509999999)
                   let q51 := Q 505000000
                   let q52 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q50 q51) q47) (Slack 692000000)
                   have q53 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q52)
                   have q54 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q53)
                   let q55 := Tropic.Step.cost q5 (Scale.v pound)
                   have q56 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                         (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                         (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 4 (Tropic.Step.cost q5 (Q 509999999)) 33 rfl rfl
                   have q57 := Tropic.Mag.marked _ _ _ _ _ q56 (Tropic.Mag.rightMark _ _ _ _ q54)
                   have q58 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509999999 rfl
                   have q59 := @Iff.mp _ (¬Tropic.Cmp q5 q51 (Q 509999999) q42) (@Iff.refl _) (Q_gap q58)
                   have q60 := Tropic.Mag.weak _ _ _ q40 _ _ (@Tropic.spot_intro q5 _ 3 _ 33 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q5 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.leftMark _ _ _ _ q54)
                   have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q42 33 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q57 _ q60)
                   have q62 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                         (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                         (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 1 q42 33 rfl rfl
                   have q63 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                         (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                         (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 3 (Q 509999999) 33 rfl rfl
                   have q64 := @Iff.mp _ (¬Tropic.Cmp q5 q40 (Q 509999999) q42) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                   have q65 := Tropic.checked q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                      (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                      (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8) (Tropic.fork q5 12
                     (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51) (Tropic.fork q5 18 (fun h =>
                     Tropic.Step.cost q5 q47) fun h => q47)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 33 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))) 33 rfl rfl
                   have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q63 q64 q49 _ q61 q65
                   have q67 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) (Slack 692000000) q42) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                   have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q52 _ (@Tropic.Mag.ofOne q5 _ _ q62)) _ (@Tropic.Mag.plus q5 _ q52 _ (@Tropic.Mag.marked q5 _ q52 _ _ (@Tropic.spot_intro q5 _ 6 _ 33 rfl rfl)
                     (@Tropic.Mag.rightMark q5 q52 _ _ (Tropic.Mag.rootMark q5 q52))) _ (@Tropic.Mag.weak q5 _ q52 q40 _ _ (@Tropic.spot_intro q5 _ 5 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 33 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                     (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.leftMark _ _ _ _ q54)))
                   have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ (@Tropic.spot_intro q5 _ 5 _ 33 rfl rfl) q67 q49 _ q68 (@Tropic.checked q5 _ _ 33 rfl (@Eq.refl Bool true))
                   have q70 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q69) (@Tropic.Mag.forceOut q5 _ q52 q51 q42 _ q62 _ _ q63 q59 q49 _ q61 q65)
                   have q71 := Tropic.Mag.joinOut _ _ _ _ q70 (@Tropic.Mag.forceOut q5 _ q52 q47 q42 _ q62 _ _ (@Tropic.spot_intro q5 _ 5 _ 33 rfl rfl) q48 q49 _ q68 (@Tropic.checked q5 _ _ 33 rfl (@Eq.refl Bool true)))
                   have q74 := Tropic.X.NF.atom q5 (hnatCast (SlackN 690000000))
                   have q75 := Tropic.Op.subRow q5 (hnatCast q3) (hnatCast (SlackN 690000000))
                   have q76 := Tropic.Op.aliasEq q5 (hnatCast q3) q34 (Cash.NSARules.nat_mul (hcard D) q2)
                   have q77 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q8 (nat_lit 2) q14)
                   have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 (@Eq.refl Bool true)
                   have q79 := Tropic.X.NF.scale q5 q34 (hnatCast q3) q35 q35 0 1 0 0 (@Eq.refl Bool true) q76 q38 q78
                   have q80 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q35
                   have q81 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (hnatCast (SlackN 690000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                     (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q82 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q81 q80
                   have q87 := Tropic.Op.subRow q5 (hnatCast (SlackN 690000000)) q7
                   have q88 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q89 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)
                     (hnatCast (SlackN 690000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                   have q90 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q88 q89
                   have q91 := Tropic.X.NF.sub _ _ _ _ _ _ _ q87 q74 (Tropic.X.NF.atom q5 q7) q90
                   have q92 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q7) (@SlackN_cast _))
                   have q93 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q35 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                   have q94 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q35 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩)
                     (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))))
                   have q95 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q93 q81 q94
                   have q97 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q8 (nat_lit 2) q14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q99 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q8 (nat_lit 2) q14) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q100 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q7
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                   have q101 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q99 q100
                   have q109 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q8 (nat_lit 1) q14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q110 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q8 (nat_lit 1) q14) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q123 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 8 q10 33 rfl rfl
                   have q124 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 9 q13 33 rfl rfl
                   have q125 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 10 q11 33 rfl rfl
                   have q130 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 11 q8 33 rfl rfl
                   have q131 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 12 q9 33 rfl rfl
                   have q132 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 13 q23 33 rfl rfl
                   have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q50 _ _ q56 (@Tropic.Mag.rightMark q5 q50 q40 _ (@Tropic.Mag.rootMark q5 q50))) _ (@Tropic.Mag.weak q5 _ q50 q40 _ _ q63 _ _ q56 (Tropic.Step.cost_lb q5
                     (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q59) (@Tropic.Mag.leftMark q5 q50 q40 _ (@Tropic.Mag.rootMark q5 q50)))
                   have q138 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q50 _ (@Tropic.Mag.ofOne q5 _ _ q62)) _ q137
                   have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ q63 q64 q49 _ q138 q65
                   have q142 := fun (q140 : Tropic.Good q5 false false q55) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q140)
                   have q143 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q50)
                   have q150 := fun (q136 : Tropic.Cmp q5 q40 q55 q42) => have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q55 33 rfl rfl) _ _ q62 q136 q142 q143 :); have q145 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.ofUnit q5 _ q50 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q62))) _ q144 :); have q146 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q55 33 rfl rfl) _ q145
                     (@Tropic.checked q5 _ _ 33 rfl (@Eq.refl Bool true)) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 33 rfl rfl) _ _ q62 (@And.right _ _ (@SlackS_cmp _))
                     (Tropic.Step.cmp_z _ _ _ _ q48) q146 :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ (@Tropic.spot_intro q5 _ 5 _ 33 rfl rfl) q67 q49 _ q147 (@Tropic.checked q5 _ _ 33 rfl (@Eq.refl Bool true)) :);
                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q148) :)
                   have q151 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 0 q55 33 rfl rfl
                   have q152 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 2 (Scale.v pound) 33 rfl rfl
                   have q153 := Tropic.Mag.weak _ _ _ q40 _ _ q151 _ _ q152 (Tropic.Step.cost_ub _ _ q150) q142 (Tropic.Mag.leftMark _ _ _ _ q54)
                   have q154 := Tropic.Mag.plus _ _ _ _ q153 _ (@Tropic.Mag.weak q5 _ q52 _ _ _ q152 q42 _ q62 (@And.left _ _ (@SlackS_cmp _)) (@Tropic.Step.cmp_link q5 q40 q55 _ (Tropic.Step.cost_ub _ _ q150) q142)
                     (@Tropic.Mag.rightMark q5 q52 _ _ (Tropic.Mag.rootMark q5 q52)))
                   have q155 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q52 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q62))) _ q154
                   have q156 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q55 33 rfl rfl) _ q155 (@Tropic.checked q5 _ _ 33 rfl (@Eq.refl Bool true))
                   have q159 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                   have q160 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 503000000) q51 q42) (@Iff.refl _) (Q_gap q159)
                   have q161 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 17 q51 33 rfl rfl
                   have q162 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 16 (Tropic.Step.cost q5 q51) 33 rfl rfl
                   have q163 := Tropic.Mag.weak _ _ _ q40 _ _ q161 _ _ q162 (Tropic.Step.cost_lb q5 q51) (Tropic.Step.cmp_z _ _ _ _ q160) (Tropic.Mag.leftMark _ _ _ _ q54)
                   have q164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q52 q51 _ (@Tropic.spot_intro q5 _ 16 _ 33 rfl rfl) (@Tropic.Mag.rightMark q5 q52 q50 q51 (Tropic.Mag.leftMark _ _ _ _ q53))) _ q163
                   have q168 := fun (q166 : Tropic.Good q5 false false q47) => @Iff.mp (0 < q47) (¬Tropic.Good q5 true true q47) (Tropic.Op.ltNot q5 q6 q47) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q47 true q166)
                   have q169 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 19 q47 33 rfl rfl
                   have q170 := Tropic.spot_intro q5 ({ base := 33, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q55) fun h => q42) (Tropic.fork q5 2 (fun h => Scale.v pound) (Tropic.fork q5 3
                                                          (fun h => Q 509999999) fun h => Tropic.Step.cost q5 (Q 509999999)))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Slack 692000000) fun h => Tropic.Step.cost q5 (Slack 692000000))
                                                          (Tropic.fork q5 7 (fun h => q7) (Tropic.fork q5 8 (fun h => q10) fun h => q13)))) (Tropic.fork q5 14 (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => q11) fun h => q8)
                     (Tropic.fork q5 12 (fun h => q9) (Tropic.fork q5 13 (fun h => q23) fun h => q29))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q34) fun h => Tropic.Step.cost q5 q51) (Tropic.fork q5 17 (fun h => q51)
                     (Tropic.fork q5 18 (fun h => Tropic.Step.cost q5 q47) fun h => q47)))) }) 18 (Tropic.Step.cost q5 q47) 33 rfl rfl
                   have q171 := Tropic.Mag.weak _ _ _ q40 _ _ q169 _ _ q170 (Tropic.Step.cost_lb q5 q47) q168 (Tropic.Mag.leftMark _ _ _ _ q54)
                   have q190 := fun (q188 : ¬Tropic.Good q5 true false q51) => @Iff.mp (0 < q51) (¬Tropic.Good q5 true true q51) (Tropic.Op.ltNot q5 q6 q51) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q188)
                   let q191 := Tropic.Op.mul q5 q10 q51
                   have q192 := Tropic.Step.prod_sign q5 q10 q51 q191 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q191) false false (Cash.NSARules.nat_nonneg (hcard R)) (Classical.byContradiction q190)
                   have q193 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q47 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q194 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                   have q195 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q193 q194
                   have q196 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q10 q47) (Tropic.X.NF.atom q5 q10) (Tropic.X.NF.atom q5 q47) q195
                   have q197 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q10 q47)) (Tropic.Op.leSub q5 q10 q47) row
                   have q198 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q199 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                   have q200 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q198 q193 q199
                   have q201 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q196 q197) q200
                   have q202 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q47 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q204 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                   have q205 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q193 q204
                   have q207 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q216 := fun (q214 : ¬Tropic.Good q5 true false q47) => @Iff.mp (0 < q47) (¬Tropic.Good q5 true true q47) (Tropic.Op.ltNot q5 q6 q47) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.sign_cover _ _ q214)
                   let q217 := Tropic.Op.mul q5 q13 q47
                   have q218 := Tropic.Step.prod_sign q5 q13 q47 q217 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q217) false false (Cash.NSARules.nat_nonneg (QN 505000000)) (Classical.byContradiction q216)
                   have q219 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q51 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q220 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                   have q221 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q219 q220
                   have q222 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q13 q51) (Tropic.X.NF.atom q5 q13) (Tropic.X.NF.atom q5 q51) q221
                   have q223 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 q51) (@QN_cast _))
                   have q224 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q225 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q224 q219 q199
                   have q226 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q222 q223) q225
                   have q227 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q51 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q229 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                   have q230 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q219 q229
                   have q232 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q13 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q245 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q246 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q258 := fun (q1 : ¬q3 ≤ SlackN 690000000) => have q85 := (fun (q83 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (hnatCast q3) (hnatCast (SlackN 690000000)))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q5 _ _ q3 _)
                     (@Tropic.Step.sign_cover q5 _ q83)) :); have q86 := (Tropic.X.D.good _ _ q7 _ _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q75 q79 q74 q82) (Classical.byContradiction q85) :); have q96 := (Tropic.X.D.plus _ _ _ _ _ _ q86
                     (Tropic.X.D.good _ _ q7 _ _ _ q91 q92) q95 :); have q104 := (fun (q73 : ¬Tropic.Cmp q5 q40 q7 q34) => have q98 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small q5 true q7 true q34 q35 q38 q73) q97 :);
                     have q102 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q98 q96 q101) (Tropic.X.NF.atom q5 q7) q88 :); (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _
                     (@Slack_growth _)) q102 :) :); have q114 := (fun (q72 : ¬Tropic.Cmp q5 q40 q9 q11) => have q105 := (Tropic.X.D.small q5 false q9 false q11 q15 q19 q72 :); have q106 := (Tropic.Step.of_zero q5 q9 true
                     (Tropic.X.D.donePos _ _ _ _ q105 q22) :); have q107 := (Tropic.Step.prod_sign q5 q8 q9 q23 rfl false true (Cash.NSARules.nat_nonneg (hcard D)) q106 :); have q108 := (Tropic.X.D.good q5 true q29 true q23 q25 q28 q107 :);
                     have q111 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q108 q109) q33 q110 :); have q112 := (Tropic.Step.sign_zero q5 q29 (trop_hnatCast q2) q111 :); (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.prod_right q5 q8 q29 q34 rfl q112) :) :); have q121 := (fun (q115 : Tropic.Good q5 false false q9) =>
                     have q116 := (Tropic.Step.prod_sign q5 q8 q9 q23 rfl false true (Cash.NSARules.nat_nonneg (hcard D)) (Tropic.Step.of_zero q5 q9 true q115) :); have q117 := (Tropic.X.D.good q5 true q29 true q23 q25 q28 q116 :);
                     have q118 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q117 q109) q33 q110 :); have q119 := (Tropic.Step.sign_zero q5 q29 (trop_hnatCast q2) q118 :); (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.prod_right q5 q8 q29 q34 rfl q119) :) :); have q122 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q114) q121 :);
                     have q126 := (Tropic.Mag.ofMul _ _ _ _ q123 _ _ q124 _ _ q125 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11) q122 :); have q129 := (fun (q127 : Tropic.Good q5 false false q8) => Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.prod_left q5 q8 q29 q34 rfl q127) :); have q133 := (Tropic.Mag.ofMul _ _ _ _ q130 _ _ q131 _ _ q132 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23)
                     (Tropic.Step.prod_nz q5 q8 q9 q23 rfl q129 q121) :); have q134 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q126) _ (Tropic.Mag.ofUnit _ _ q52 _ q133) :); have q135 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.ofUnit q5 _ q52 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q62))) _ q134 :); have q157 := (Tropic.Mag.weak _ _ _ _ _ _ q130 _ _ q62 d q129 q156 :); have q158 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.ofUnit q5 _ q52 _ (@Tropic.Mag.ofMul q5 _ q8 _ q130 q29 _ (@Tropic.spot_intro q5 _ 14 q29 33 rfl rfl) q34 _ (@Tropic.spot_intro q5 _ 15 q34 33 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q34) rfl) (@Eq.refl
                     (NSA.Obj.El (fixed ℝ)) q34) (@Tropic.Step.cmp_link q5 q40 q7 q34 (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q43)))) _ (Tropic.Mag.times _ _ _ _ q157 2) :); have q165 := (Tropic.Mag.plus _ _ _ _ q135 _
                     (Tropic.Mag.plus _ _ _ _ q158 _ q164) :); have q172 := (Tropic.Mag.plus _ _ _ _ q171 _ (@Tropic.Mag.weak q5 _ q52 q40 q9 _ q131 q11 _ q125 (Classical.byContradiction q114) q121 (Tropic.Mag.leftMark _ _ _ _ q54)) :);
                     have q173 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ q52 q47 _ (@Tropic.spot_intro q5 _ 18 _ 33 rfl rfl) (@Tropic.Mag.rightMark q5 q52 _ q47 q53)) _ q172 :); have q178 := (fun
                     (q174 : ¬Tropic.Cmp q5 q40 q29 q23) => have q175 := (Tropic.X.D.small q5 false q29 false q23 q25 q28 q174 :); have q176 := (Tropic.Step.prod_right q5 q8 q29 q34 rfl (Tropic.X.D.donePos _ _ _ _ q175 q33) :);
                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q43) q176 :) :); have q181 := (fun (q179 : Tropic.Good q5 false false q29) => Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.prod_right q5 q8 q29 q34 rfl q179) :); have q182 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q29 33 rfl rfl) _ _ q132
                     (Classical.byContradiction q178) q181 (Tropic.Mag.leftMark _ _ _ _ q54) :); have q183 := (Tropic.Mag.plus _ _ _ _ q182 _ (@Tropic.Mag.weak q5 _ q52 q40 q7 _ (@Tropic.spot_intro q5 _ 7 q7 33 rfl rfl) q34 _
                     (@Tropic.spot_intro q5 _ 15 q34 33 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q34) rfl) (Classical.byContradiction q104) (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Mag.leftMark _ _ _ _ q54)) :); have q187 := (fun
                     (q185 : Tropic.Good q5 false false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q114) q121 (Tropic.Step.prod_left q5 q10 q13 q11 rfl q185) :); have q211 := (fun (q184 : ¬Tropic.Cmp q5 q40 q10 q47) =>
                     have q203 := (Tropic.X.D.small q5 true q10 true q47 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q47 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q47) q184 :); have q206 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q203 q202) q201 q205 :);
                     have q208 := (Tropic.X.D.doneNeg _ _ _ _ _ q206 (Tropic.X.NF.atom q5 q10) q207 :); have q209 := (Tropic.Step.prod_sign _ _ _ q191 rfl _ _ q208 (Classical.byContradiction q190) :); (Tropic.Step.prod_nz q5 q10 q51 q191
                     (@Eq.refl (NSA.Obj.El (fixed ℝ)) q191) q187 (Tropic.Step.cmp_z _ _ _ _ q160) (Tropic.Step.sign_zero _ _ q192 q209) :) :); have q212 := (Tropic.Mag.weak _ _ _ _ _ _ q123 _ _ q169 (Classical.byContradiction q211) q187
                     (Tropic.Mag.leftMark _ _ _ _ q54) :); have q242 := (fun (q45 : ¬Tropic.Good q5 false false q13) => have q236 := (fun (q213 : ¬Tropic.Cmp q5 q40 q13 q51) => have q228 := (Tropic.X.D.small q5 true q13 true q51
                     (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q51 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                     (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q51) q213 :); have q231 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q228 q227) q226 q230 :); have q233 := (Tropic.X.D.doneNeg _ _ _ _ _ q231
                     (Tropic.X.NF.atom q5 q13) q232 :); have q234 := (Tropic.Step.prod_sign _ _ _ q217 rfl _ _ q233 (Classical.byContradiction q216) :); (Tropic.Step.prod_nz q5 q13 q47 q217 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q217) q45 q168
                     (Tropic.Step.sign_zero _ _ q218 q234) :) :); have q237 := (Tropic.Mag.weak _ _ _ _ _ _ q124 _ _ q161 (Classical.byContradiction q236) q45 (Tropic.Mag.leftMark _ _ _ _ q54) :);
                     have q238 := (Tropic.Mag.plus _ _ _ _ q183 _ (Tropic.Mag.plus _ _ _ _ q212 _ q237) :); have q239 := (Tropic.Mag.plus _ _ _ _ q165 _ (Tropic.Mag.plus _ _ _ _ q173 _ q238) :);
                     have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _ q62 _ _ (@Tropic.spot_intro q5 _ 7 q7 33 rfl rfl) q43 q49 _ q239 (@Tropic.checked q5 _ _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
                     (Tropic.Mag.joinOut _ _ _ _ q71 q240) :) :); have q243 := (Tropic.Step.prod_right q5 q10 q13 q11 rfl (Classical.byContradiction q242) :); have q244 := (Tropic.X.D.good q5 true q9 true q11 q15 q19
                     (Tropic.Step.of_zero q5 q11 true q243) :); have q247 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q244 q245) q22 q246 :); have q248 := (Tropic.Step.prod_sign q5 q8 q9 q23 rfl false true
                     (Cash.NSARules.nat_nonneg (hcard D)) q247 :); have q249 := (Tropic.X.D.good q5 true q29 true q23 q25 q28 q248 :); have q250 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q249 q109) q33 q110 :);
                     have q251 := (Tropic.Step.prod_sign q5 q8 q29 q34 rfl false true (Cash.NSARules.nat_nonneg (hcard D)) q250 :); have q253 := (fun (q39 : Tropic.Cmp q5 q40 q7 q34) => Tropic.Step.cmp_link _ _ _ _ q39
                     (Tropic.Step.cmp_z _ _ _ _ q43) (Tropic.Step.sign_zero _ _ q44 q251) :); have q254 := (Tropic.X.D.small q5 true q7 true q34 q35 q38 q253 :); have q255 := (Tropic.X.D.plus _ _ _ _ _ _
                     (Tropic.X.D.negate _ _ _ _ _ q254 q97) q96 q101 :); have q256 := (Tropic.X.D.doneNeg _ _ _ _ _ q255 (Tropic.X.NF.atom q5 q7) q88 :);
                     (@Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 q6 q7) (@And.left _ _ (@Slack_growth _)) q256 :)
                   exact Classical.byContradiction q258)
  have b : (hcard Dot * hcard R + rainBits) * hcard D * hcard D ≤ lanes := by
    unfold lanes; (set_option backward.isDefEq.respectTransparency false in
                   let q2 := hcard Dot * hcard R + rainBits
                   let q3 := q2 * hcard D
                   let q4 := q3 * hcard D
                   let q6 := fixed ℝ
                   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                   let q8 : Tropic.Kit := { K := NSA.Obj.El q6, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                   let q9 := Tropic.Step.two q8
                   let q10 := Q 509700000
                   let q11 : (Hy ℝ) := hnatCast (hcard Block)
                   let q12 := Tropic.Step.zero q8
                   have q13 := Tropic.Op.subRow q8 q11 (hnatCast (QN 509700000))
                   have q14 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast (QN 509700000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))
                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q15 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q11 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q16 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q14 q15
                   have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ q13 (Tropic.X.NF.atom q8 q11) (Tropic.X.NF.atom q8 (hnatCast (QN 509700000))) q16
                   have q18 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q11 _) (@card_fin_cast _))
                   have q19 := Tropic.Op.subRow q8 (hnatCast (QN 509700000)) q10
                   let q20 := @Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))
                   have q21 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q22 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast (QN 509700000))
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q23 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q21 q22
                   have q24 := Tropic.X.NF.sub _ _ _ _ _ _ _ q19 (Tropic.X.NF.atom q8 (hnatCast (QN 509700000))) (Tropic.X.NF.atom q8 q10) q23
                   have q25 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q10) (@QN_cast _))
                   have q26 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q20)
                   have q27 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q14 q26
                   have q28 := @Cash.Proof.aj (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q20) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q29 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q27 q28
                   have q30 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q10 _ _ _ q17 q18) (Tropic.X.D.good _ _ q10 _ _ _ q24 q25) q29
                   have q31 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
                     (⟨0, 1, 0⟩) rfl
                   have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   have q34 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q20)
                   have q35 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q33 q34
                   have q39 := fun (q5 : ¬Tropic.Cmp q8 q9 q10 q11) => have q32 := (Tropic.X.D.small q8 true q10 true q11 (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q11) q5 :); have q36 := (Tropic.X.D.plus _ _ _ _ _ _
                     (Tropic.X.D.negate _ _ _ _ _ q32 q31) q30 q35 :); have q37 := (Tropic.X.D.doneNeg _ _ _ _ _ q36 (Tropic.X.NF.atom q8 q10) q21 :);
                     (@Iff.mp (0 < q10) (¬Tropic.Good q8 true true q10) (Tropic.Op.ltNot q8 q12 q10) (@And.left _ _ (@Q_large _)) q37 :)
                   have q40 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509700000 rfl
                   let q41 := Tropic.Step.one q8
                   have q42 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 506000000) q10 q41) (@Iff.refl _) (Q_gap q40)
                   have q43 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q11 _) (@card_fin_cast _))
                   have q44 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El q6) (Tropic.X.NF.setup q8))
                   have q45 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q14 q31 q44
                   have q46 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q17 q43) q45
                   let q48 := Q 509999999
                   let q49 := Slack 692000000
                   have q50 := @Iff.mp _ (¬Tropic.Cmp q8 q48 q49 q41) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                   have q51 := @Nat.le_of_ble_eq_true (Nat.succ 692000000) 695000000 rfl
                   let q52 := Slack 695000000
                   have q53 := @Iff.mp _ (¬Tropic.Cmp q8 q52 q49 q41) (@Iff.refl _) (Slack_gap q51)
                   have q54 := Tropic.Step.cmp_link q8 (Scale.v pound) q49 q41 (@And.right _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q53)
                   let q55 := Tropic.Step.cost q8 (Scale.v pound)
                   let q56 := Slack 690000000
                   let q57 : (Hy ℝ) := hnatCast (hcard Dot)
                   let q58 : (Hy ℝ) := hnatCast (hcard R)
                   let q59 := q57 * q58
                   let q60 : (Hy ℝ) := hnatCast q2
                   let q61 : (Hy ℝ) := hnatCast (hcard D)
                   let q62 := q60 * q61
                   let q63 : (Hy ℝ) := hnatCast q3
                   let q64 := q63 * q61
                   let q65 : (Hy ℝ) := hnatCast (hcard Pairing)
                   let q66 := q11 * q65
                   let q67 : (Hy ℝ) := hnatCast (hcard Bit)
                   let q68 : (Hy ℝ) := hnatCast (hcard Bank)
                   let q69 := q67 * q68
                   let q70 : (Hy ℝ) := hnatCast rainBits
                   have q71 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                         (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                         q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                         q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 4 (Tropic.Step.cost q8 q49) 51 rfl rfl
                   let q72 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q48 (Q 506000000)) q10) q52) q49
                   have q73 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q72)
                   have q74 := Tropic.Mag.weak _ _ _ q9 _ _ (@Tropic.spot_intro q8 _ 3 q49 51 rfl rfl) _ _ q71 (Tropic.Step.cost_lb q8 q49) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q8 q72)
                   have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q71 q73) _ q74
                   have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q41 51 rfl rfl))) _ q75
                   have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q41 51 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 3 _ 51 rfl rfl) q50 q54 _ q76 (@Tropic.checked q8 _ _ 51 rfl rfl)
                   have q78 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                         (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                         q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                         q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 6 (Tropic.Step.cost q8 q10) 51 rfl rfl
                   have q79 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q72 _ q52 (@Tropic.Mag.leftMark q8 q72 _ q49 (Tropic.Mag.rootMark q8 q72)))
                   have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q78 q79) _ (@Tropic.Mag.weak q8 _ q72 q9 q10 _ (@Tropic.spot_intro q8 _ 5 q10 51 rfl rfl) _ _ q78 (@Tropic.Step.cost_lb q8 q10)
                     (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q8 q72))
                   have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q72 _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q41 51 rfl rfl))) _ q80
                   have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q41 51 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 5 q10 51 rfl rfl) q42 q54 _ q81 (@Tropic.checked q8 _ _ 51 rfl rfl)
                   have q83 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q72 _ q10 (@Tropic.Mag.leftMark q8 q72 _ q52 (@Tropic.Mag.leftMark q8 q72 _ q49 (Tropic.Mag.rootMark q8 q72))))
                   have q84 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                         (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                         q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                         q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 8 (Tropic.Step.cost q8 q48) 51 rfl rfl
                   have q85 := @Nat.le_of_ble_eq_true (Nat.succ 509700000) 509999999 rfl
                   have q86 := @Iff.mp _ (¬Tropic.Cmp q8 q10 q48 q41) (@Iff.refl _) (Q_gap q85)
                   have q87 := Tropic.Mag.weak _ _ _ q9 _ _ (@Tropic.spot_intro q8 _ 7 q48 51 rfl rfl) _ _ q84 (Tropic.Step.cost_lb q8 q48) (Tropic.Step.cmp_z _ _ _ _ q86) (Tropic.Mag.twoMark q8 q72)
                   have q88 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q84 q83) _ q87
                   have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q72 _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q41 51 rfl rfl))) _ q88
                   have q90 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                         (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                         q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                         q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 1 q41 51 rfl rfl
                   have q91 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                         (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                         q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                         q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 7 q48 51 rfl rfl
                   have q92 := Tropic.checked q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                      (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => q48)
                                                      (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h => q60))))
                                                      (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64) fun h =>
                     q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8 (Q 506000000)))
                     (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 51 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 7))))))) 51 rfl rfl
                   have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ q90 _ _ q91 q86 q54 _ q89 q92
                   have q94 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q82) q93
                   have q95 := Tropic.Mag.joinOut _ _ _ _ q94 (@Tropic.Mag.forceOut q8 _ q72 q52 q41 _ q90 q49 _ (@Tropic.spot_intro q8 _ 3 q49 51 rfl rfl) q53 q54 _ q76 (@Tropic.checked q8 _ _ 51 rfl rfl))
                   have q96 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q72 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q90))) 2
                   have q99 := Tropic.Op.aliasEq q8 q63 q62 (Cash.NSARules.nat_mul q2 (hcard D))
                   let q100 : (Hy ℝ) := hnatCast (hcard Dot * hcard R)
                   have q101 := Tropic.Op.aliasEq q8 q100 q59 (Cash.NSARules.nat_mul (hcard Dot) (hcard R))
                   let q102 := @Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))
                   let q103 := @Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q102
                   let q104 := @Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) q102)
                   have q105 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q102
                   have q106 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q57 _ _ _ 1 q105
                   have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
                   have q108 := Tropic.X.NF.mul q8 q57 q58 q59 (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8)))) q103 q104 (@Eq.refl (NSA.Obj.El q6) q59) (Tropic.X.NF.atom q8 q57) (Tropic.X.NF.atom q8 q58) q107
                   have q109 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) q102)
                   have q110 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 (@Eq.refl Bool true)
                   have q111 := Tropic.X.NF.scale q8 q59 q100 q104 q104 0 1 0 0 (@Eq.refl Bool true) q101 q108 q110
                   let q112 := q100 + q70
                   let q113 := @Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))
                   let q114 := @Cash.Proof.node (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q113 q104
                   have q115 := @Cash.Proof.ajs (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q104 q113
                   have q116 := Tropic.X.NF.add q8 q100 q70 q112 q104 q113 q114 (@Eq.refl (NSA.Obj.El q6) q112) q111 (Tropic.X.NF.atom q8 q70) q115
                   have q117 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))
                   have q118 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
                   have q119 := @Cash.Proof.aj (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q113 q104
                   have q120 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q118 q110 q119
                   have q121 := Tropic.X.NF.scale q8 q112 q60 q114 q114 0 1 0 0 rfl (@Tropic.Op.aliasEq q8 q60 _ (@Cash.NSARules.nat_add _ _)) q116 q120
                   let q122 := @Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))
                   have q123 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q122
                   have q124 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q58 _ _ _ 1 q123
                   have q125 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q57 _ _ _ 1 q124
                   have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 (@Eq.refl Bool true)
                   have q127 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q70 _ _ _ 1 q123
                   have q128 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
                   have q129 := @Cash.Proof.ajs (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) q122))
                     (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58
                     (nat_lit 1) q122)))
                   have q130 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q128 q126 q129
                   let q131 := @Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q122
                   let q132 := @Cash.Proof.node (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) q122))) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70
                     (nat_lit 1) q122))
                   have q133 := Tropic.X.NF.mul q8 q60 q61 q62 q114 q131 q132 rfl q121 (Tropic.X.NF.atom q8 q61) q130
                   have q134 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) q122))
                   have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 (@Eq.refl Bool true)
                   have q136 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) q122)
                   have q137 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q136 (@Eq.refl Bool true)
                   have q138 := @Cash.Proof.aj (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) q122))) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70
                     (nat_lit 1) q122))
                   have q139 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q135 q137 q138
                   have q140 := Tropic.X.NF.scale q8 q62 q63 q132 q132 0 1 0 0 (@Eq.refl Bool true) q99 q133 q139
                   have q141 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))
                   have q142 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q61 _ _ _ 1 1 q141
                   have q143 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q58 _ _ _ 1 q142
                   have q144 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q57 _ _ _ 1 q143
                   have q145 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
                   have q146 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q70 _ _ _ 1 q142
                   have q147 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
                   have q148 := @Cash.Proof.ajs (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))))
                     (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))))
                   have q149 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q145 q147 q148
                   let q150 := @Cash.Proof.node (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                     (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps
                     (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))))
                   have q151 := Tropic.X.NF.mul q8 q63 q61 q64 q132 q131 q150 rfl q140 (Tropic.X.NF.atom q8 q61) q149
                   have q153 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q154 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q153 q154 q44
                   let q156 : (Hy ℝ) := hnatCast q4
                   have q157 := Tropic.Op.aliasEq q8 q156 q64 (Cash.NSARules.nat_mul q3 (hcard D))
                   have q158 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q159 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 (@Eq.refl Bool true)
                   have q160 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))))
                   have q161 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 (@Eq.refl Bool true)
                   have q162 := @Cash.Proof.aj (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                     (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps
                     (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))))
                   have q163 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q159 q161 q162
                   have q164 := Tropic.X.NF.scale q8 q64 q156 q150 q150 0 1 0 0 (@Eq.refl Bool true) q157 q151 q163
                   have q165 := Tropic.X.NF.atom q8 (hnatCast (SlackN 690000000))
                   have q166 := Tropic.Op.subRow q8 q156 (hnatCast (SlackN 690000000))
                   have q167 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast (SlackN 690000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q168 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))))
                   have q169 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q167 q168
                   have q170 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q169 q162
                   have q171 := Tropic.X.NF.sub _ _ _ _ _ _ _ q166 q164 q165 q170
                   have q176 := Tropic.Op.subRow q8 (hnatCast (SlackN 690000000)) q56
                   have q177 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q56 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   have q178 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast
                     (SlackN 690000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q179 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q177 q178
                   have q180 := Tropic.X.NF.sub _ _ _ _ _ _ _ q176 q165 (Tropic.X.NF.atom q8 q56) q179
                   have q181 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q56) (@SlackN_cast _))
                   have q182 := @Cash.Proof.ajs (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))))
                     (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q56 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q183 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                     (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q56 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8)))))))
                   have q184 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q182 q167 q183
                   have q185 := @Cash.Proof.aj (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))) (@Cash.Proof.node (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf
                     (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q56 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))))))
                   have q186 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q184 q185
                   have q188 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q189 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1)
                     (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q61 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q190 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q56 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q191 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q189 q190
                   have q192 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q56 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q193 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q188 q191 q192
                   have q198 := @Nat.le_of_ble_eq_true (Nat.succ 690000000) 692000000 rfl
                   have q199 := @Iff.mp _ (¬Tropic.Cmp q8 q49 q56 q41) (@Iff.refl _) (Slack_gap q198)
                   have q200 := Tropic.Step.prod_sign q8 q60 q61 q62 rfl false false (trop_hnatCast q2) (Cash.NSARules.nat_nonneg (hcard D))
                   have q201 := Tropic.X.D.good q8 true q63 false q62 q132 q133 q200
                   have q203 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q49 _ q71 (@Tropic.Mag.rightMark q8 _ q48 q49 (@Tropic.Mag.rootMark q8 _))) _ (@Tropic.Mag.weak q8 _ _ q9 q49 _
                     (@Tropic.spot_intro q8 _ 3 q49 51 rfl rfl) _ _ q71 (Tropic.Step.cost_lb q8 q49) (Tropic.Step.cmp_z _ _ _ _ q53) (@Tropic.Mag.twoMark q8 _))
                   have q204 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q90)) _ q203
                   have q205 := Tropic.Mag.forceOut _ _ _ _ _ _ q90 _ _ (@Tropic.spot_intro q8 _ 3 q49 51 rfl rfl) q50 q54 _ q204 (@Tropic.checked q8 _ _ 51 rfl (@Eq.refl Bool true))
                   let q206 := Tropic.Mag.join q8 q48 q49
                   have q207 := Tropic.Mag.ofUnit _ _ q206 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q90))
                   have q211 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) q122))
                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q212 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) q122) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q213 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q211 q212 q44
                   have q214 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) q122))
                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q215 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) q122) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q216 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q214 q215 q44
                   have q228 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 13 q60 51 rfl rfl
                   have q229 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 14 q61 51 rfl rfl
                   have q230 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 15 q62 51 rfl rfl
                   have q234 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q48 _ q84 (@Tropic.Mag.rightMark q8 _ q9 q48 (@Tropic.Mag.rootMark q8 _))) _ (@Tropic.Mag.weak q8 _ _ q9 q48 _ q91 _ _ q84 (Tropic.Step.cost_lb q8 q48)
                     (Tropic.Step.cmp_z _ _ _ _ q86) (@Tropic.Mag.leftMark q8 _ q9 q48 (@Tropic.Mag.rootMark q8 _)))
                   have q235 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q90)) _ q234
                   have q236 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q48 q41) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                   have q237 := Tropic.Mag.forceOut _ _ _ _ _ _ q90 _ _ q91 q236 q54 _ q235 q92
                   have q240 := fun (q238 : Tropic.Good q8 false false q55) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q238)
                   have q247 := fun (q233 : Tropic.Cmp q8 q9 q55 q41) => have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q55 51 rfl rfl) _ _ q90 q233 q240 (@Tropic.Mag.leftMark q8 _ q9 q48
                     (@Tropic.Mag.rootMark q8 _)) :); have q242 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q90))) _ q241 :); have q243 := (Tropic.Mag.forceMark _ _ _ _ _
                     (@Tropic.spot_intro q8 _ 0 q55 51 rfl rfl) _ q242 (@Tropic.checked q8 _ _ 51 rfl (@Eq.refl Bool true)) :); have q244 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 q49 51 rfl rfl) _ _ q90 (@And.right _ _
                     (@SlackS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q53) q243 :); have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _ q90 _ _ (@Tropic.spot_intro q8 _ 3 q49 51 rfl rfl) q50 q54 _ q244 (@Tropic.checked q8 _ _ 51 rfl
                     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q237 q245) :)
                   have q248 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 0 q55 51 rfl rfl
                   have q249 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 2 (Scale.v pound) 51 rfl rfl
                   have q250 := Tropic.Mag.weak _ _ _ q9 _ _ q248 _ _ q249 (Tropic.Step.cost_ub _ _ q247) q240 (Tropic.Mag.twoMark q8 q206)
                   have q251 := Tropic.Mag.plus _ _ _ _ q250 _ (@Tropic.Mag.weak q8 _ q206 q49 _ _ q249 q41 _ q90 (@And.left _ _ (@SlackS_cmp _)) (@Tropic.Step.cmp_link q8 q9 q55 _ (Tropic.Step.cost_ub _ _ q247) q240)
                     (@Tropic.Mag.rightMark q8 q206 q48 q49 (@Tropic.Mag.rootMark q8 q206)))
                   have q252 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q55 51 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q207 _ q251) (@Tropic.checked q8 _ _ 51 rfl (@Eq.refl Bool true))
                   have q271 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
                     (⟨0, 1, 0⟩) rfl
                   have q273 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) q102) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q274 := @Cash.Proof.ajs (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) q102))
                     (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q276 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   have q277 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) q102) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q278 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q276 q277 q44
                   have q286 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 10 q57 51 rfl rfl
                   have q287 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 11 q58 51 rfl rfl
                   have q288 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 12 q59 51 rfl rfl
                   have q291 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q72 q9 q55 _ q248 _ _ q249 (Tropic.Step.cost_ub _ _ q247) q240 (Tropic.Mag.twoMark q8 q72)) _ (@Tropic.Mag.weak q8 _ q72 q49 _ _ q249 q41 _ q90 (@And.left _ _
                     (@SlackS_cmp _)) (@Tropic.Step.cmp_link q8 q9 q55 _ (Tropic.Step.cost_ub _ _ q247) q240) q73)
                   have q292 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q72 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q90))) _ q291
                   have q293 := Tropic.Mag.forceMark _ _ _ _ _ q248 _ q292 (@Tropic.checked q8 _ _ 51 rfl (@Eq.refl Bool true))
                   have q298 := Cash.NSARules.nat_nonneg (hcard (ProdObj Block Pairing))
                   let q299 := @Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))
                   let q300 := @Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q11 (nat_lit 1) q299)
                   have q301 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q299
                   have q302 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q11 _ _ _ 1 q301
                   have q303 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q302 rfl
                   have q304 := Tropic.X.NF.mul q8 q11 q65 q66 (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q299) q300 (@Eq.refl (NSA.Obj.El q6) q66) (Tropic.X.NF.atom q8 q11) (Tropic.X.NF.atom q8 q65) q303
                   have q306 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q11 (nat_lit 1) q299) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q307 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q11 (nat_lit 1) q299) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q308 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q309 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q307 q308
                   have q310 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q57 q66) (Tropic.X.NF.atom q8 q57) q304 q309
                   have q311 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q57 q66) (@card_prod_cast _ _))
                   have q312 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
                     (⟨0, 1, 0⟩) rfl
                   have q313 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q307 q312 q44
                   have q314 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q57 _ _ _ q310 q311) q313
                   have q315 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q316 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q307 q315
                   have q318 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q57 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   have q327 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 18 q11 51 rfl rfl
                   have q328 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 19 q65 51 rfl rfl
                   have q329 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 20 q66 51 rfl rfl
                   have q332 := Cash.NSARules.nat_nonneg (hcard (ProdObj Bit Bank))
                   let q333 := @Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q68 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))
                   let q334 := @Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q67 (nat_lit 1) q333)
                   have q335 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q333
                   have q336 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q67 _ _ _ 1 q335
                   have q337 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q336 rfl
                   have q338 := Tropic.X.NF.mul q8 q67 q68 q69 (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q67 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q333) q334 (@Eq.refl (NSA.Obj.El q6) q69) (Tropic.X.NF.atom q8 q67) (Tropic.X.NF.atom q8 q68) q337
                   have q340 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q67 (nat_lit 1) q333) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q341 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q67 (nat_lit 1) q333) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q342 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q299)
                   have q343 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q341 q342
                   have q344 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q65 q69) (Tropic.X.NF.atom q8 q65) q338 q343
                   have q345 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q65 q69) (@card_prod_cast _ _))
                   have q346 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q299 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q347 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q346 q341 q44
                   have q348 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q65 _ _ _ q344 q345) q347
                   have q349 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q299)
                   have q350 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q341 q349
                   have q352 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q299 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q361 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 21 q67 51 rfl rfl
                   have q362 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 22 q68 51 rfl rfl
                   have q363 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 23 q69 51 rfl rfl
                   have q365 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q72 _ q10 (@Tropic.Mag.leftMark q8 q72 _ q52 (@Tropic.Mag.leftMark q8 q72 _ q49 (Tropic.Mag.rootMark q8 q72))))
                   have q366 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 24 (Tropic.Step.cost q8 (Q 506000000)) 51 rfl rfl
                   have q369 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 506000000 rfl
                   let q370 := Q 505000000
                   have q371 := @Iff.mp _ (¬Tropic.Cmp q8 q370 (Q 506000000) q41) (@Iff.refl _) (Q_gap q369)
                   have q372 := Tropic.Mag.weak _ _ _ q9 _ _ (@Tropic.spot_intro q8 _ 25 _ 51 rfl rfl) _ _ q366 (Tropic.Step.cost_lb q8 (Q 506000000)) (Tropic.Step.cmp_z _ _ _ _ q371) (Tropic.Mag.twoMark q8 q72)
                   have q377 := fun (q375 : Tropic.Good q8 false false q52) => @Iff.mp (0 < q52) (¬Tropic.Good q8 true true q52) (Tropic.Op.ltNot q8 q12 q52) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q8 q52 true q375)
                   have q378 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 27 q52 51 rfl rfl
                   have q379 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 26 (Tropic.Step.cost q8 q52) 51 rfl rfl
                   have q380 := Tropic.Mag.weak _ _ _ q9 _ _ q378 _ _ q379 (Tropic.Step.cost_lb q8 q52) q377 (Tropic.Mag.twoMark q8 q72)
                   have q381 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ q72 q52 _ (@Tropic.spot_intro q8 _ 26 _ 51 rfl rfl) (@Tropic.Mag.rightMark q8 q72 _ q52 (@Tropic.Mag.leftMark q8 q72 _ q49
                     (Tropic.Mag.rootMark q8 q72)))) _ q380
                   let q388 : (Hy ℝ) := hnatCast (QN 505000000)
                   have q389 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q370 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   have q390 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q388 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q391 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q389 q390
                   have q392 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q388 q370) (Tropic.X.NF.atom q8 q388) (Tropic.X.NF.atom q8 q370) q391
                   have q393 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q388 q370) (@QN_cast _))
                   have q395 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q388 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
                     (⟨0, 1, 0⟩) rfl
                   have q396 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q388 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   have q397 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q370 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q398 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q396 q397
                   have q402 := fun (q387 : ¬Tropic.Cmp q8 q9 q370 q388) => have q394 := (Tropic.X.D.small q8 true q370 true q388 (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8) q388 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q388) q387 :); have q399 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q394 q395)
                     (Tropic.X.D.good _ _ q370 _ _ _ q392 q393) q398 :); have q400 := (Tropic.X.D.doneNeg _ _ _ _ _ q399 (Tropic.X.NF.atom q8 q370) q389 :);
                     (@Iff.mp (0 < q370) (¬Tropic.Good q8 true true q370) (Tropic.Op.ltNot q8 q12 q370) (@And.left _ _ (@Q_large _)) q400 :)
                   have q403 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                   have q404 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 503000000) q370 q41) (@Iff.refl _) (Q_gap q403)
                   have q405 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q402) (Tropic.Step.cmp_z _ _ _ _ q404)
                   let q406 : (Hy ℝ) := hnatCast (hcard R * J)
                   let q407 := q58 * hnatCast J
                   have q408 := Tropic.Op.aliasEq q8 q406 q407 (Cash.NSARules.nat_mul (hcard R) J)
                   let q409 := @Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q388
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q410 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q388 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))
                   have q411 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q58 _ _ _ 1 q410
                   have q412 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q411 (@Eq.refl Bool true)
                   have q413 := Tropic.X.NF.mul q8 q58 q388 q407 q103 (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q388 (nat_lit 1) (@Cash.Proof.eps
                     (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))) q409 (@Eq.refl (NSA.Obj.El q6) q407) (Tropic.X.NF.atom q8 q58) (Tropic.X.NF.atom q8 q388) q412
                   have q414 := @Cash.Proof.epsL (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q58 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q388 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q415 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q414 (@Eq.refl Bool true)
                   have q416 := Tropic.X.NF.scale q8 q407 q406 q409 q409 0 1 0 0 (@Eq.refl Bool true) q408 q413 q415
                   have q417 := Tropic.X.D.good q8 true q407 false q406 q409 q416 (trop_hnatCast (hcard R * J))
                   have q418 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   have q419 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q103
                   have q420 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q418 q419
                   have q421 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q58 q52) (Tropic.X.NF.atom q8 q58) (Tropic.X.NF.atom q8 q52) q420
                   have q422 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q58 q52)) (Tropic.Op.leSub q8 q58 q52) row
                   have q423 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q424 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q423 q418 q44
                   have q425 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q58 _ _ _ q421 q422) q424
                   have q426 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
                     (⟨0, 1, 0⟩) rfl
                   have q428 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q102)
                   have q429 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q418 q428
                   have q431 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q440 := Tropic.Op.subRow q8 q68 (hnatCast (QN 506000000))
                   have q441 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast (QN 506000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))
                     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q442 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q333)
                   have q443 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q441 q442
                   have q444 := Tropic.X.NF.sub _ _ _ _ _ _ _ q440 (Tropic.X.NF.atom q8 q68) (Tropic.X.NF.atom q8 (hnatCast (QN 506000000))) q443
                   have q445 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q68 _) (@card_fin_cast _))
                   have q446 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q447 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q441 q446 q44
                   have q448 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q68 _ _ _ q444 q445) q447
                   have q449 := Tropic.Op.subRow q8 (hnatCast (QN 506000000)) (Q 506000000)
                   have q450 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (Q 506000000) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   have q451 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast (QN 506000000))
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q452 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q450 q451
                   have q453 := Tropic.X.NF.sub _ _ _ _ _ _ _ q449 (Tropic.X.NF.atom q8 (hnatCast (QN 506000000))) (Tropic.X.NF.atom q8 (Q 506000000)) q452
                   have q454 := Tropic.Op.eqSub q8 (hnatCast (QN 506000000)) (Q 506000000)
                   have q455 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (hnatCast (QN 506000000)) (Q 506000000))) q454 (QN_cast 506000000)
                   have q456 := Tropic.X.D.good _ _ q68 _ _ _ q453 (Tropic.Step.of_zero _ _ true q455)
                   have q457 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast (QN 506000000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))
                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q458 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q450 q457 q44
                   have q459 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (Q 506000000) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
                     (⟨0, 1, 0⟩) rfl
                   have q461 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast (QN 506000000))
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q462 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q450 q461
                   have q464 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q333)
                   have q465 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q457 q464
                   have q466 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q333 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                   have q478 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q141 rfl
                   have q479 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q141 rfl
                   have q480 := Tropic.X.NF.scale q8 q41 2 (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (NSA.Obj.El q6)
                     (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) 0 2 1 0 rfl (Tropic.Op.castRow q8 2) (Tropic.X.NF.one q8) q479
                   have q481 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                   have q482 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q67 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q483 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q481 q482
                   have q484 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q67 2) (Tropic.X.NF.atom q8 q67) q480 q483
                   have q485 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q67 _) card_bit_cast)
                   have q486 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q67 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
                     (⟨0, 1, 0⟩) rfl
                   have q487 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q481 q486 q44
                   have q488 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q67 _ _ _ q484 q485) q487
                   have q489 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q67 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q490 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q481 q489
                   have q492 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q67 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                     (⟨1, 0, 0⟩) rfl
                   have q504 := Tropic.spot_intro q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                          (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                          q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                          q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) 9 q56 51 rfl rfl
                   have q505 := Tropic.checked q8 ({ base := 51, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q55) (Tropic.fork q8 1 (fun h => q41) fun h => Scale.v pound)) (Tropic.fork q8 4
                                                       (Tropic.fork q8 3 (fun h => q49) fun h => Tropic.Step.cost q8 q49) (Tropic.fork q8 5 (fun h => q10) fun h => Tropic.Step.cost q8 q10))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h =>
                                                       q48) (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q48) fun h => q56)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q57) fun h => q58) (Tropic.fork q8 12 (fun h => q59) fun h =>
                                                       q60)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14 (fun h => q61) (Tropic.fork q8 15 (fun h => q62) fun h => q63)) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h => q64)
                     fun h => q11) (Tropic.fork q8 19 (fun h => q65) fun h => q66))) (Tropic.fork q8 24 (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q67) fun h => q68) (Tropic.fork q8 23 (fun h => q69) fun h => Tropic.Step.cost q8
                     (Q 506000000))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Q 506000000) fun h => Tropic.Step.cost q8 q52) (Tropic.fork q8 27 (fun h => q52) fun h => q70)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 51 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))) 2)
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 51 13)) (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 16))
                     (Tropic.Pack.spot (Nat.pow 51 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 51 14)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 51 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23)))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 51 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 51 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 51 26))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 51 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 12))
                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11)))) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 19))))))
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 51 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18)))))))))) 51 rfl rfl
                   have q510 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q511 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q10) (@QN_cast _))
                   have q512 := @Cash.Proof.cLeaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast (QN 509700000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))
                     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q513 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q512 q21 q44
                   have q514 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q24 q511) q513
                   have q515 := @Cash.Proof.azr (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (hnatCast (QN 509700000))
                     (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q516 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q21 q515
                   have q518 := @Cash.Proof.azl (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q11 (nat_lit 1)
                     (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8))))
                   have q519 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q512 q518
                   have q523 := fun (q1 : ¬q4 ≤ SlackN 690000000) => have q174 := (fun (q172 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q156 (hnatCast (SlackN 690000000)))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q8 _ _ q4 _)
                     (@Tropic.Step.sign_cover q8 _ q172)) :); have q175 := (Tropic.X.D.good _ _ q56 _ _ _ q171 (Classical.byContradiction q174) :); have q187 := (Tropic.X.D.plus _ _ _ _ _ _ q175
                     (Tropic.X.D.good _ _ q56 _ _ _ q180 q181) q186 :); have q197 := (fun (q98 : ¬Tropic.Cmp q8 q9 q56 q64) => have q152 := (Tropic.X.D.small q8 true q56 true q64 q150 q151 q98 :); have q194 := (Tropic.X.D.plus _ _ _ _ _ _
                     (Tropic.X.D.negate _ _ _ _ _ q152 q155) q187 q193 :); have q195 := (Tropic.X.D.doneNeg _ _ _ _ _ q194 (Tropic.X.NF.atom q8 q56) q177 :); (@Iff.mp (0 < q56) (¬Tropic.Good q8 true true q56) (Tropic.Op.ltNot q8 q12 q56)
                     (@And.left _ _ (@Slack_growth _)) q195 :) :); have q220 := (fun (q208 : Tropic.Good q8 false false q60) => have q209 := (Tropic.Step.prod_sign q8 q60 q61 q62 rfl true false (Tropic.Step.of_zero q8 q60 true q208)
                     (Cash.NSARules.nat_nonneg (hcard D)) :); have q210 := (Tropic.X.D.good q8 true q63 true q62 q132 q133 q209 :); have q217 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q210 q213) q140 q216 :);
                     have q218 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q201 q140) q217 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q199)
                     (Tropic.Step.prod_left q8 q63 q61 q64 rfl q218) :) :); have q227 := (fun (q221 : Tropic.Good q8 false false q61) => have q222 := (Tropic.Step.prod_sign q8 q60 q61 q62 rfl false true (trop_hnatCast q2)
                     (Tropic.Step.of_zero q8 q61 true q221) :); have q223 := (Tropic.X.D.good q8 true q63 true q62 q132 q133 q222 :); have q224 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q223 q213) q140 q216 :);
                     have q225 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q201 q140) q224 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q199)
                     (Tropic.Step.prod_left q8 q63 q61 q64 rfl q225) :) :); have q231 := (Tropic.Mag.ofMul _ _ _ _ q228 _ _ q229 _ _ q230 (@Eq.refl (NSA.Obj.El q6) q62) (Tropic.Step.prod_nz q8 q60 q61 q62 rfl q220 q227) :);
                     have q232 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q207 2) _ (Tropic.Mag.ofUnit _ _ q206 _ q231) :); have q259 := (fun (q255 : ¬Tropic.Cmp q8 q9 q63 q62) =>
                     have q256 := (Tropic.X.D.small q8 false q63 false q62 q132 q133 q255 :); have q257 := (Tropic.Step.prod_left q8 q63 q61 q64 rfl (Tropic.X.D.donePos _ _ _ _ q256 q140) :); (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q199) q257 :) :); have q262 := (fun (q260 : Tropic.Good q8 false false q63) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q197)
                     (Tropic.Step.cmp_z _ _ _ _ q199) (Tropic.Step.prod_left q8 q63 q61 q64 rfl q260) :); have q263 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 16 q63 51 rfl rfl) _ _ q230 (Classical.byContradiction q259) q262
                     (Tropic.Mag.twoMark q8 q206) :); have q264 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 _ q206 _ (@Tropic.Mag.weak q8 _ q206 _ q61 _ q229 q41 _ q90 d q227 q252) 2) _ q263 :); have q269 := (fun
                     (q202 : Tropic.Cmp q8 q9 q60 q70) => have q253 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 28 q70 51 rfl rfl) _ _ q90 rain_few (Tropic.Step.cmp_link _ _ _ _ q202 q220) q252 :);
                     have q254 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q206 _ (@Tropic.Mag.ofMul q8 _ q63 _ (@Tropic.spot_intro q8 _ 16 q63 51 rfl rfl) q61 _ q229 q64 _ (@Tropic.spot_intro q8 _ 17 q64 51 rfl rfl) rfl
                     (@Tropic.Step.cmp_link q8 q9 q56 q64 (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q199)))) _ q253 :); have q265 := (Tropic.Mag.plus _ _ _ _ q264 _ (@Tropic.Mag.plus q8 _ q206 _
                     (@Tropic.Mag.weak q8 _ q206 q9 q56 _ (@Tropic.spot_intro q8 _ 9 q56 51 rfl rfl) q64 _ (@Tropic.spot_intro q8 _ 17 q64 51 rfl rfl) (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q199)
                     (Tropic.Mag.twoMark q8 q206)) _ (@Tropic.Mag.weak q8 _ q206 q9 q60 _ q228 q70 _ (@Tropic.spot_intro q8 _ 28 q70 51 rfl rfl) q202 q220 (Tropic.Mag.twoMark q8 q206))) :); have q266 := (Tropic.Mag.plus _ _ _ _
                     (Tropic.Mag.plus _ _ _ _ q232 _ q254) _ q265 :); have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ q90 _ _ (@Tropic.spot_intro q8 _ 9 q56 51 rfl rfl) q199 q54 _ q266 (@Tropic.checked q8 _ _ 51 rfl (@Eq.refl Bool true)) :);
                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q205 q267) :) :); have q270 := (Tropic.X.D.small q8 true q60 true q70 q113 (Tropic.X.NF.atom q8 q70) q269 :); have q284 := (fun (q97 : ¬Tropic.Cmp q8 q9 q60 q59) =>
                     have q272 := (Tropic.X.D.small q8 true q60 true q59 q104 q108 q97 :); have q275 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q272 q273) (Tropic.X.D.negate _ _ _ _ _ q270 q271) q274 :);
                     have q279 := (Tropic.Step.prod_sign q8 q60 q61 q62 rfl true false (Tropic.X.D.doneNeg _ _ _ _ _ q275 q121 q278) (Cash.NSARules.nat_nonneg (hcard D)) :);
                     have q280 := (Tropic.X.D.good q8 true q63 true q62 q132 q133 q279 :); have q281 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q280 q213) q140 q216 :); have q282 := (Tropic.Step.sign_zero _ _
                     (Tropic.X.D.donePos _ _ _ _ q201 q140) q281 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q199) (Tropic.Step.prod_left q8 q63 q61 q64 rfl q282) :) :);
                     have q285 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q284) q220 :); have q289 := (Tropic.Mag.ofMul _ _ _ _ q286 _ _ q287 _ _ q288 (@Eq.refl (NSA.Obj.El q6) q59) q285 :);
                     have q290 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.ofUnit _ _ q72 _ q289) :); have q294 := (Tropic.Mag.weak _ _ _ _ _ _ q229 _ _ q90 d q227 q293 :); have q295 := (Tropic.Mag.plus _ _ _ _
                     (@Tropic.Mag.ofUnit q8 _ q72 _ (@Tropic.Mag.ofMul q8 _ q63 _ (@Tropic.spot_intro q8 _ 16 q63 51 rfl rfl) q61 _ q229 q64 _ (@Tropic.spot_intro q8 _ 17 q64 51 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q9 q56 q64
                     (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q199)))) _ (Tropic.Mag.times _ _ _ _ q294 2) :); have q296 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q72 _ q231) _ q295 :); have q322 := (fun
                     (q297 : ¬Tropic.Cmp q8 q9 q57 q66) => have q305 := (Tropic.X.D.small q8 true q57 true q66 q300 q304 q297 :); have q317 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q305 q306) q314 q316 :);
                     have q319 := (Tropic.X.D.doneNeg _ _ _ _ _ q317 (Tropic.X.NF.atom q8 q57) q318 :); have q320 := (Tropic.Step.prod_left q8 q57 q58 q59 rfl (Tropic.Step.sign_zero q8 q57 q298 q319) :); (Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q284) q220 q320 :) :); have q325 := (fun (q323 : Tropic.Good q8 false false q57) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q284) q220
                     (Tropic.Step.prod_left q8 q57 q58 q59 rfl q323) :); have q326 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q322) q325 :); have q330 := (Tropic.Mag.ofMul _ _ _ _ q327 _ _ q328 _ _ q329 (@Eq.refl
                     (NSA.Obj.El q6) q66) q326 :); have q356 := (fun (q331 : ¬Tropic.Cmp q8 q9 q65 q69) => have q339 := (Tropic.X.D.small q8 true q65 true q69 q334 q338 q331 :); have q351 := (Tropic.X.D.plus _ _ _ _ _ _
                     (Tropic.X.D.negate _ _ _ _ _ q339 q340) q348 q350 :); have q353 := (Tropic.X.D.doneNeg _ _ _ _ _ q351 (Tropic.X.NF.atom q8 q65) q352 :); have q354 := (Tropic.Step.prod_right q8 q11 q65 q66 rfl
                     (Tropic.Step.sign_zero q8 q65 q332 q353) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q322) q325 q354 :) :); have q359 := (fun (q357 : Tropic.Good q8 false false q65) => Tropic.Step.cmp_link _ _ _ _
                     (Classical.byContradiction q322) q325 (Tropic.Step.prod_right q8 q11 q65 q66 rfl q357) :); have q360 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q356) q359 :);
                     have q364 := (Tropic.Mag.ofMul _ _ _ _ q361 _ _ q362 _ _ q363 (@Eq.refl (NSA.Obj.El q6) q69) q360 :); have q367 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q364) _
                     (Tropic.Mag.marked _ _ _ _ _ q366 q365) :); have q368 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q72 _ q330) _ q367 :); have q373 := (Tropic.Mag.plus _ _ _ _ q368 _ (Tropic.Mag.plus _ _ _ _ q372 _ q80) :);
                     have q374 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q290 _ q296) _ q373 :); have q382 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q72 q9 q63 _ (@Tropic.spot_intro q8 _ 16 q63 51 rfl rfl) q62 _ q230
                     (Classical.byContradiction q259) q262 (Tropic.Mag.twoMark q8 q72)) _ (@Tropic.Mag.plus q8 _ q72 _ (@Tropic.Mag.weak q8 _ q72 q9 q56 _ (@Tropic.spot_intro q8 _ 9 q56 51 rfl rfl) q64 _
                     (@Tropic.spot_intro q8 _ 17 q64 51 rfl rfl) (Classical.byContradiction q197) (Tropic.Step.cmp_z _ _ _ _ q199) (Tropic.Mag.twoMark q8 q72)) _ (@Tropic.Mag.weak q8 _ q72 q9 q60 _ q228 q59 _ q288
                     (Classical.byContradiction q284) q220 (Tropic.Mag.twoMark q8 q72))) :); have q386 := (fun (q384 : Tropic.Good q8 false false q58) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q284) q220
                     (Tropic.Step.prod_right q8 q57 q58 q59 rfl q384) :); have q436 := (fun (q383 : ¬Tropic.Cmp q8 q9 q58 q52) => have q427 := (Tropic.X.D.small q8 true q58 true q52 (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8)
                     (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q6) (Tropic.X.NF.setup q8) q52 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q6) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q52) q383 :); have q430 := (Tropic.X.D.plus _ _ _ _ _ _
                     (Tropic.X.D.negate _ _ _ _ _ q427 q426) q425 q429 :); have q432 := (Tropic.X.D.doneNeg _ _ _ _ _ q430 (Tropic.X.NF.atom q8 q58) q431 :); have q433 := (Tropic.Step.prod_sign q8 q58 q388 q407 rfl true false q432
                     (Cash.NSARules.nat_nonneg (QN 505000000)) :); have q434 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q417 q413) q433 :); (Tropic.Step.prod_nz q8 q58 q388 q407 rfl q386 q405 q434 :) :);
                     have q437 := (Tropic.Mag.weak _ _ _ _ _ _ q287 _ _ q378 (Classical.byContradiction q436) q386 (Tropic.Mag.twoMark q8 q72) :); have q438 := (Tropic.Mag.plus _ _ _ _ q437 _ (@Tropic.Mag.plus q8 _ q72 _
                     (@Tropic.Mag.weak q8 _ q72 q9 q57 _ q286 q66 _ q329 (Classical.byContradiction q322) q325 (Tropic.Mag.twoMark q8 q72)) _ (@Tropic.Mag.weak q8 _ q72 q9 q65 _ q328 q69 _ q363 (Classical.byContradiction q356) q359
                     (Tropic.Mag.twoMark q8 q72))) :); have q470 := (fun (q439 : ¬Tropic.Promo q8 true q68 (Q 506000000)) => have q460 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q8 q68 _ _ _ (Tropic.X.NF.atom q8
                     (Q 506000000)) q439) q459 :); have q463 := (Tropic.X.D.plus _ _ _ _ _ _ q460 (Tropic.X.D.negate _ _ _ _ _ q456 q458) q462 :); have q467 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q448 q463 q465)
                     (Tropic.X.NF.atom q8 q68) q466 :); have q468 := (Tropic.Step.sign_zero q8 q68 (Cash.NSARules.nat_nonneg (hcard (HFin N))) q467 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q356) q359
                     (Tropic.Step.prod_right q8 q67 q68 q69 rfl q468) :) :); have q471 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q470) :); have q474 := (fun (q472 : Tropic.Good q8 false false q68) =>
                     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q356) q359 (Tropic.Step.prod_right q8 q67 q68 q69 rfl q472) :); have q475 := (Tropic.Mag.weak _ _ _ q9 _ _ q362 _ _
                     (@Tropic.spot_intro q8 _ 25 _ 51 rfl rfl) q471 q474 (Tropic.Mag.twoMark q8 q72) :); have q496 := (fun (q476 : ¬Tropic.Cmp q8 q9 q67 q41) => have q477 := (Tropic.X.D.small _ true _ true q41 _
                     (Tropic.X.NF.one q8) q476 :); have q491 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q477 q478) q488 q490 :); have q493 := (Tropic.X.D.doneNeg _ _ _ _ _ q491 (Tropic.X.NF.atom q8 q67) q492 :);
                     have q494 := (Tropic.Step.sign_zero q8 q67 (Cash.NSARules.nat_nonneg (hcard Bit)) q493 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q356) q359 (Tropic.Step.prod_left q8 q67 q68 q69 rfl q494) :) :);
                     have q499 := (fun (q497 : Tropic.Good q8 false false q67) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q356) q359 (Tropic.Step.prod_left q8 q67 q68 q69 rfl q497) :);
                     have q500 := (Tropic.Mag.weak _ _ _ _ _ _ q361 _ _ q90 (Classical.byContradiction q496) q499 (Tropic.Mag.twoMark q8 q72) :); have q508 := (fun (q47 : Tropic.Cmp q8 q9 q11 q10) =>
                     have q501 := (Tropic.Mag.plus _ _ _ _ q500 _ (@Tropic.Mag.weak q8 _ q72 q9 q11 _ q327 q10 _ (@Tropic.spot_intro q8 _ 5 q10 51 rfl rfl) q47 (@Tropic.Step.cmp_link q8 q9 q10 q11 (Classical.byContradiction q39)
                     (Tropic.Step.cmp_z _ _ _ _ q42)) (Tropic.Mag.twoMark q8 q72)) :); have q502 := (Tropic.Mag.plus _ _ _ _ q438 _ (Tropic.Mag.plus _ _ _ _ q475 _ q501) :); have q503 := (Tropic.Mag.plus _ _ _ _
                     (Tropic.Mag.plus _ _ _ _ q381 _ q382) _ q502 :); have q506 := (Tropic.Mag.forceOut _ _ _ _ _ _ q90 _ _ q504 q199 q54 _ (Tropic.Mag.plus _ _ _ _ q374 _ q503) q505 :); (Tropic.Mag.finish _ _
                     (Tropic.Mag.joinOut _ _ _ _ q95 q506) :) :); have q509 := (Tropic.X.D.small q8 true q11 true q10 (@Cash.Proof.leaf (NSA.Obj.El q6) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q20) (Tropic.X.NF.atom q8 q10) q508 :);
                     have q517 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q509 q510) q514 q516 :); have q520 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q46 q517 q519) (Tropic.X.NF.atom q8 q11) q33 :);
                     have q521 := (Tropic.Step.sign_zero q8 q11 (Cash.NSARules.nat_nonneg (hcard (HFin repeats))) q520 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q42) q521 :)
                   exact Classical.byContradiction q523)
  let Ω := D ⟶ᵢ D ⟶ᵢ Samples (Tape Dot R)
  obtain ⟨Z,f,n,e,h⟩ :
      ∃ (Z : NSA.Obj.{0}), HFinite Z ∧ Nonempty Z ∧ ∃
        (e : HEquiv (Lane I lanes) (Ω ×ᵢ Z)),
        ∀ p x, ifst (e (relay p x)) =
          every D (every D (perform (R:=R) k p)) (ifst (e x)) := by
    have r : HFinite R := inferInstance
    have i : HFinite I := inferInstance
    have a := rain_card
    (suffices q0 : ∀ {x19 : Type}, (Finite x19) → ∀ {x21 : Type}, (Finite x21) → ∀ (capture : ℕ), ∀ (x24 : ℕ), ∀ (x25 : ℕ), ∀ (x26 : ℕ), (@Eq ℕ (@Nat.card (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x24
       (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25)))) (Nat.cast (nat_lit 2) ^ x26)) → ∀ (x28 : ℕ), ∀ (x29 : ℕ), ∀ (x30 : ℕ), (Nat.card (Fin (Nat.cast (nat_lit 2) * x28)) * (Nat.card (Fin
       (Nat.cast (nat_lit 2) * x28)) * (Nat.card x21 * x29)) ≤ x30) → ∀ (x32 : ℕ), ∀ (x33 : ℕ), ((Nat.card (Fin x32 × Bool × Fin x33) * Nat.card x21 + x26) * Nat.card (Fin (Nat.cast (nat_lit 2) * x28)) * Nat.card (Fin (Nat.cast
       (nat_lit 2) * x28)) ≤ x30) → ∀ (x35 : Fin x29 × x19 ↪ Fin x33), ∀ (x36 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x32), @Exists Type (fun (Z : Type) => @And (Finite Z) (@And (Nonempty Z) (@Exists (@Equiv
       (Fin x30 → (x19 → Bool) × Bool) (@Prod ((Fin (Nat.cast (nat_lit 2) * x28)) → (Fin (Nat.cast (nat_lit 2) * x28)) → @Prod (x21 → Fin x32 × Bool × Fin x33 → Bool) (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
       (@HSub.hSub ℕ ℕ ℕ _ x24 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25)))) Z)) (fun (e : @Equiv (Fin x30 → (x19 → Bool) × Bool) (@Prod ((Fin (Nat.cast (nat_lit 2) * x28)) → (Fin
       (Nat.cast (nat_lit 2) * x28)) → @Prod (x21 → Fin x32 × Bool × Fin x33 → Bool) (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x24 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) (Fin x25)))) Z)) => ∀ (p : (x19 → Bool) ≃ (x19 → Bool)), ∀ (x : Fin x30 → (x19 → Bool) × Bool), @Eq ((Fin (Nat.cast (nat_lit 2) * x28)) → (Fin (Nat.cast (nat_lit 2) * x28)) → @Prod
       (x21 → Fin x32 × Bool × Fin x33 → Bool) (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x24 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25))))
       ((DFunLike.coe e (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin x30)) (Equiv.prodCongr p (Equiv.refl Bool))) x)).1) (@DFunLike.coe (@Equiv ((Fin (Nat.cast (nat_lit 2) * x28)) → (Fin (Nat.cast (nat_lit 2) * x28)) → @Prod
       (x21 → Fin x32 × Bool × Fin x33 → Bool) (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x24 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25)))) ((Fin (Nat.cast
       (nat_lit 2) * x28)) → (Fin (Nat.cast (nat_lit 2) * x28)) → @Prod (x21 → Fin x32 × Bool × Fin x33 → Bool) (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x24 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))
       (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25))))) ((Fin (Nat.cast (nat_lit 2) * x28)) → (Fin (Nat.cast (nat_lit 2) * x28)) → @Prod (x21 → Fin x32 × Bool × Fin x33 → Bool) (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _
       (@HSub.hSub ℕ ℕ ℕ _ x24 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25)))) (fun (x41 : (Fin (Nat.cast (nat_lit 2) * x28)) → (Fin (Nat.cast (nat_lit 2) * x28)) → @Prod
       (x21 → Fin x32 × Bool × Fin x33 → Bool) (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x24 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25)))) => (Fin
       (Nat.cast (nat_lit 2) * x28)) → (Fin (Nat.cast (nat_lit 2) * x28)) → @Prod (x21 → Fin x32 × Bool × Fin x33 → Bool) (@Prod (Fin capture) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ x24 (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin x25)))) _ (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * x28))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * x28)))
       (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl x21) (Local.echo (Function.Embedding.trans
       (Function.Embedding.trans x35 { toFun := fun (i : Fin x33) => (false, i), inj' := active._proof_3
                                         ⟨PUnit.unit, x33⟩ }) { toFun := fun (x : Bool × Fin x33) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1 ⟨⟨⟨PUnit.unit, x33⟩, x32⟩, x36⟩⟩, x), inj' := pointPatch._proof_7
                                                                  ⟨⟨⟨PUnit.unit, x33⟩, x32⟩, x36⟩ }) p)) (Equiv.refl (Fin capture × Fin (x24 - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin x25)))))
       ((DFunLike.coe e x).1)))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := GermKit.U.standard Type
        let q29 := courses + 1
        have q41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q47 := Tilt.m (tilt G)
        let q52 := hcard D * (hcard R * J)
        let q54 := 2 * q47
        have q60 := @instMulHy._proof_1 ℕ instMulNat (hcard D) (hcard R * J)
        let q78 := hcard Dot * hcard R
        let q79 := q78 + rainBits
        let q80 := q79 * hcard D
        have q81 := @instMulHy._proof_1 ℕ instMulNat (hcard Dot) (hcard R)
        let q121 := ProdObj (HFin J) I
        let q145 := Packet I
        let q151 := Lane I lanes
        let q179 := Tape Dot R
        let q207 := Samples q179
        let q210 := Arr D q207
        let q326 := Arr D q210
        have q337 := @thenPatch._proof_1 q121 Pairing Dot (thenPatch k active) pointPatch
        have q427 := fun (q1 : ShelfModel.Stage) => have q425 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q5 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ q4 _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q424 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q422 := (fun (q8 : ShelfModel.Sample → Type)
          (q9 : Rep q6.stage R q8) => have q10 := (Transfer.tr_fact (IsHFinite R) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ R _ q8 (@Transfer.Prog.models_empty _) q9)) :);
          have q421 : (∀ (q11 : Reidx q6.stage), (∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) → Transfer.Need q11.stage (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge
            (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℕ) (QN (OfNat.ofNat (nat_lit 506000000)))) (std ℕ) (QN (OfNat.ofNat (nat_lit 509700000)))) (std ℕ) (SlackN (OfNat.ofNat (nat_lit 690000000))))
            (std ℕ) (QN (OfNat.ofNat (nat_lit 505000000)))) (std ℕ) q47) (std ℕ) rainBits) (std ℕ) (QN (OfNat.ofNat (nat_lit 509050000)))) (std ℕ) (QN (OfNat.ofNat (nat_lit 509400000)))) (std ℕ) (QN (OfNat.ofNat (nat_lit 509600000))))
            (∃ (x : NSA.Obj.El q4), HFinite x ∧ Nonempty (NSA.Obj.El x) ∧ ∃ (e : NSA.Obj.El (HEquiv q151 (ProdObj Ω x))), ∀ (p : NSA.Obj.El (HPerm q145)) (x_1 : NSA.Obj.El q151), ifst (HEquiv.eval e (HEquiv.eval
            (relay p) x_1)) = HEquiv.eval (every D (every D (perform k p))) (ifst (HEquiv.eval e x_1)))) := (fun (q11 : Reidx q6.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => let q13 := (q11.stage :);
          have q419 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q13 (QN 509600000) q14) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ breadth _ q14 (@Transfer.Prog.models_empty q13) q15 :);
          have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Throw _ (fun i => Fin (q14 i)) (@Transfer.Prog.models_empty q13) q23 :); have q417 := (fun
          (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q13 (QN 509400000) q16) => have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat height 1) _ (@Transfer.Prog.models_push q13 _ _ _ _ _ _ _
          (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ _ _ q16 (@Transfer.Prog.models_empty q13) q17) (@Transfer.tr_std q13 ℕ _)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q16 i - 1)
          (@Transfer.Prog.models_empty q13) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q26 (@Transfer.tr_std q13 ℕ 1) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => q16 i - 1 + 1) (@Transfer.Prog.models_empty q13) q28 :);
          have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Level _ (fun i => Fin (q16 i - 1 + 1)) (@Transfer.Prog.models_empty q13) q31 :);
          have q415 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q13 (QN 509050000) q18) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _ q18 (@Transfer.Prog.models_empty q13) q19 :);
          have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Jog _ (fun i => Fin (q18 i)) q32 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Level Jog) _ (fun i => Fin (q16 i - 1 + 1) × Fin (q18 i)) q24 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Rain _ (fun i => Fin (q14 i) × Fin (q16 i - 1 + 1) × Fin (q18 i)) (@Transfer.Prog.models_empty q13) q38 :);
          have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Rain) _ q39 :); have q413 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q13 rainBits q20) => have q42 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 rainBits) _ (@Transfer.Prog.models_push q13 _ _ _ _ _ _ q20 (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13) (@Transfer.tr_std q13 ℕ _)) q21) :);
          have q411 := (fun (q43 : Reidx q13) (q44 : (∀ (i : ShelfModel.Sample), Nat.card (Fin (q14 (q43.run i)) × Fin (q16 (q43.run i) - 1 + 1) × Fin (q18 (q43.run i))) = Nat.cast 2 ^ q20 (q43.run i) :)) =>
          have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q8 (q11.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q9 q11) q43) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _
          (hcard._proof_1 R) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard R) _ (fun i => Nat.card (q8 (q11.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q62 :); have q409 := (fun
          (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q43.stage q47 q45) => have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q47) _ (@Transfer.Prog.models_push _ _ _ _ _ q47 _ q45 (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) (@Transfer.tr_std _ ℕ _)) q46) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q54 _ (fun i => Nat.cast 2 * q45 i)
          (@Transfer.Prog.models_empty q43.stage) q53 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => Fin (Nat.cast 2 * q45 i))
          (@Transfer.Prog.models_empty q43.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 D) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard D) _ (fun i => Nat.card (Fin
          (Nat.cast 2 * q45 i))) (@Transfer.Prog.models_empty q43.stage) q58 :); have q407 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q43.stage (QN 505000000) q48) => have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ J _ q48 q63 q49 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (hcard R) J) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard R * J) _ (fun i =>
          Nat.card (q8 (q11.run (q43.run i))) * q48 i) q59 q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q52 _ (fun i => Nat.card (Fin (Nat.cast 2 * q45 i)) * (Nat.card (q8 (q11.run (q43.run i))) * q48 i)) q59
          (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q66) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat (hcard D) q52) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (hcard D * q52) _ (fun i => Nat.card (Fin (Nat.cast 2 * q45 i)) * (Nat.card (Fin (Nat.cast 2 * q45 i)) * (Nat.card (q8 (q11.run (q43.run i))) * q48 i))) (@Transfer.Prog.models_empty q43.stage) q68 :); have q405 := (fun
          (q50 : ShelfModel.Sample → ℕ) (q51 : Rep q43.stage (SlackN 690000000) q50) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q50 q69 q51 :); have q71 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q70 :); have q404 := (fun (q72 : Reidx q43.stage) (q73 : ∀ (i : ShelfModel.Sample), Nat.card (Fin (Nat.cast 2 * q45 (q72.run i))) * (Nat.card (Fin (Nat.cast 2 * q45 (q72.run i))) * (Nat.card (q8 (q11.run (q43.run
          (q72.run i)))) * q48 (q72.run i))) ≤ q50 (q72.run i)) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q72.stage) (@Transfer.tr_std q72.stage Type Bool) :);
          have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q47) _ (@Transfer.Prog.models_push _ _ _ _ _ q47 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72.stage)
          (@Transfer.tr_std _ ℕ _)) (@Rep.reidx _ _ _ q47 q45 q46 q72)) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q54 _ (fun i => Nat.cast 2 * q45 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) q100 :);
          have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => Fin (Nat.cast 2 * q45 (q72.run i)))
          (@Transfer.Prog.models_empty q72.stage) q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 D) _ q103 :); have q118 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q43) q72 :); have q402 := (fun
          (q74 : ShelfModel.Sample → ℕ) (q75 : Rep q72.stage (QN 509700000) q74) => have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q74 (@Transfer.Prog.models_empty q72.stage) q75 :);
          have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Block _ (fun i => Fin (q74 i)) (@Transfer.Prog.models_empty q72.stage) q83 :);
          have q400 := (fun (q76 : ShelfModel.Sample → ℕ) (q77 : Rep q72.stage (QN 506000000) q76) => have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q76 (@Transfer.Prog.models_empty q72.stage) q77 :);
          have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q76 i)) q85 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q76 i)) q84 q89 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q90 :);
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Dot _ (fun i => Fin (q74 i) × Bool × Fin (q76 i)) (@Transfer.Prog.models_empty q72.stage) q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
          (hcard._proof_1 Dot) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Dot) _ (fun i => Nat.card (Fin (q74 i) × Bool × Fin (q76 i))) (@Transfer.Prog.models_empty q72.stage) q93 :);
          have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard R) _ (fun i => Nat.card (q8 (q11.run (q43.run (q72.run i))))) q94 (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 R) _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ q4 _ R _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ R _ (Rep.reidx (Rep.reidx q9 q11) q43) q72))) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q78 _ (fun i => Nat.card (Fin
          (q74 i) × Bool × Fin (q76 i)) * Nat.card (q8 (q11.run (q43.run (q72.run i))))) (@Transfer.Prog.models_empty q72.stage) (Transfer.Prog.rep_read _ _ _ _ _ q81 _ q95) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ rainBits _ (fun i => q20 (q43.run (q72.run i))) q96 (Rep.reidx (Rep.reidx q21 q43) q72) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q78 rainBits) _ q97 :);
          have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q79 _ (fun i => Nat.card (Fin (q74 i) × Bool × Fin (q76 i)) * Nat.card (q8 (q11.run (q43.run (q72.run i)))) + q20 (q43.run (q72.run i)))
          (@Transfer.Prog.models_empty q72.stage) q98 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard D) _ (fun i => Nat.card (Fin (Nat.cast 2 * q45 (q72.run i)))) q99 q104 :);
          have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q79 (hcard D)) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q80 _ (fun i => (Nat.card (Fin (q74 i) × Bool × Fin
          (q76 i)) * Nat.card (q8 (q11.run (q43.run (q72.run i)))) + q20 (q43.run (q72.run i))) * Nat.card (Fin (Nat.cast 2 * q45 (q72.run i)))) (@Transfer.Prog.models_empty q72.stage) q106 :); have q108 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (hcard D) _ (fun i => Nat.card (Fin (Nat.cast 2 * q45 (q72.run i)))) q107 q104 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q80 (hcard D)) _ q108 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q80 * hcard D) _ (fun i => (Nat.card (Fin (q74 i) × Bool × Fin (q76 i)) * Nat.card (q8 (q11.run (q43.run (q72.run i)))) + q20 (q43.run (q72.run i))) * Nat.card
          (Fin (Nat.cast 2 * q45 (q72.run i))) * Nat.card (Fin (Nat.cast 2 * q45 (q72.run i)))) (@Transfer.Prog.models_empty q72.stage) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q50
          (q72.run i)) q110 (Rep.reidx q51 q72) :); have q112 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q111 :); have q399 := (fun (q113 : Reidx q72.stage) (q114 : ∀ (i : ShelfModel.Sample), (Nat.card (Fin (q74
          (q113.run i)) × Bool × Fin (q76 (q113.run i))) * Nat.card (q8 (q11.run (q43.run (q72.run (q113.run i))))) + q20 (q43.run (q72.run (q113.run i)))) * Nat.card (Fin (Nat.cast 2 * q45 (q72.run (q113.run i)))) * Nat.card (Fin
          (Nat.cast 2 * q45 (q72.run (q113.run i)))) ≤ q50 (q72.run (q113.run i))) => have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q48 (q72.run (q113.run i))) (@Transfer.Prog.models_empty q113.stage)
          (Rep.reidx (Rep.reidx q49 q72) q113) :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin J) _ (fun i => Fin (q48 (q72.run
          (q113.run i)))) (@Transfer.Prog.models_empty q113.stage) q116 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q11.run (q43.run (q72.run (q113.run i)))))) q117 (Rep.reidx q118 q113) :);
          have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q119 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q121 _ (fun i => Fin (q48 (q72.run (q113.run i))) × q2 (q6.run (q11.run (q43.run
          (q72.run (q113.run i)))))) (@Transfer.Prog.models_empty q113.stage) q120 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q76 (q113.run i))) q122 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q113.stage) (@Rep.reidx _ _ _ _ q76 q77 q113))) :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q123 :);
          have q181 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q43) q72) q113 :); have q186 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q43) q72) q113 :); have q197 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q43) q72) q113 :); have q398 := (fun
          (q125 : Reidx q113.stage) (q126 : (i : ShelfModel.Sample) → Fin (q48 (q72.run (q113.run (q125.run i)))) × q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run i)))))) ↪ Fin (q76 (q113.run (q125.run i))))
          (q127 : Rep q125.stage k q126) => have q128 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q125.stage) (@Transfer.tr_std q125.stage ℕ 0) :);
          have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q74 (q113.run (q125.run i))) q128 (Rep.reidx (Rep.reidx q75 q113) q125) :); have q130 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q129 :); have q138 := (Rep.reidx (Rep.reidx (Rep.reidx q51 q72) q113) q125 :); have q154 := (Rep.reidx (Rep.reidx (Rep.reidx q46 q72) q113) q125 :); have q396 := (fun (q131 : Reidx q125.stage)
          (q132 : ∀ (i : ShelfModel.Sample), 0 < q74 (q113.run (q125.run (q131.run i)))) => have q160 := (Rep.reidx (@Rep.reidx _ q4 _ R _ (@Rep.reidx _ q4 _ R _ (@Rep.reidx _ q4 _ R _ (Rep.reidx
          (Rep.reidx q9 q11) q43) q72) q113) q125) q131 :); have q162 := (Rep.reidx (Rep.reidx (Rep.reidx q75 q113) q125) q131 :); have q167 := (Rep.reidx (Rep.reidx (Rep.reidx q77 q113) q125) q131 :);
          have q388 : (∀ (q133 : Obj.{0}) (q134 : Reidx q131.stage) (q135 : ShelfModel.Sample → Type), Rep q134.stage (α := fun (i : ShelfModel.Sample) => Type) q133 q135 → Transfer.Tr q134.stage (Fact (IsHFinite q133) ∧ Nonempty
            (NSA.Obj.El q133) ∧ ∃ (x : NSA.Obj.El (HEquiv q151 (ProdObj Ω q133))), ∀ (p : NSA.Obj.El (HPerm q145)) (x_1 : NSA.Obj.El q151), ifst (HEquiv.eval x (HEquiv.eval (relay p) x_1)) = HEquiv.eval (every D (every D (perform k p)))
            (ifst (HEquiv.eval x x_1))) fun (i : ShelfModel.Sample) => Finite (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type) () (q135 i)).2 ∧ Nonempty (q135 i) ∧ ∃ (y : (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2
            (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast
            (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run
            (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) × q135 i), ∀ (p : (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run i)))))))) → Bool) ≃ (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool)) (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run
            (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool), Eq (α := Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run
            (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) ((DFunLike.coe (α := Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run i)))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
            (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
            (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat
            (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) × q135 i) y (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run
            (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run i)))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) =>
            Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run
            (q113.run (q125.run (q131.run (q134.run i)))))))) (Equiv.prodCongr p (Equiv.refl Bool))) x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run i)))))))) → Bool) × Bool)).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
            (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
            (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat
            (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) (DFunLike.coe (F := (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast
            (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin
            (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast
            (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin
            (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))))) (β := fun (x : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin
            (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run
            (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) => Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
            (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run
            (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl
            (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))))) (Local.echo (n := q48 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run
            (q131.run (q134.run i)))))) (Function.Embedding.trans (q126 (q131.run (q134.run i))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run i)))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run i)))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i)))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1
                                                                                                         ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run
                                                                                                         (q131.run (q134.run i)))))) (q74 (q113.run (q125.run (q131.run (q134.run i))))), q132 (q134.run i)⟩⟩, x), inj' := pointPatch._proof_7
                                                                                                         ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run
            (q131.run (q134.run i)))))) (q74 (q113.run (q125.run (q131.run (q134.run i))))), q132 (q134.run i)⟩ }) p)) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run
            (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))))))) : (Fin (Nat.cast (nat_lit 2) * q45 (q72.run
            (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin
            (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run
            (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))))
            (DFunLike.coe (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) => (Fin (Nat.cast
            (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run i)))))))) × q135 i) y x).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8
            (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run
            (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run i))))))))) := (fun (q133 : Obj) (q134 : Reidx q131.stage) (q135 : ShelfModel.Sample → Type) (q136 : Rep q134.stage q133 q135) => have q137 := (Transfer.tr_fact (IsHFinite q133) _
          (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q133 _ q135 (@Transfer.Prog.models_empty _) q136)) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q50
          (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) (@Transfer.Prog.models_empty q134.stage) (Rep.reidx (Rep.reidx q138 q131) q134) :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q139 :);
          have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin lanes) _ (fun i => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) (@Transfer.Prog.models_empty q134.stage) q140 :);
          have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))))) (@Transfer.Prog.models_empty q134.stage) (@Rep.reidx _ q4 _ I _
          (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx q118 q113) q125) q131) q134) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q142 (@Transfer.tr_std q134.stage Type Bool) :);
          have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q143 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q145 _ (fun i => q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))))) → Bool) (@Transfer.Prog.models_empty q134.stage) q144 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q146 (@Transfer.tr_std q134.stage Type Bool) :);
          have q148 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj q145 Bit) _ (fun i => (q2 (q6.run (q11.run (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) q141 q148 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q149 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q151 _ (fun i =>
          Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) (@Transfer.Prog.models_empty q134.stage) q150 :);
          have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q134.stage) (@Transfer.tr_std q134.stage ℕ (Nat.cast 2)) :); have q155 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) q153 (Rep.reidx (Rep.reidx q154 q131) q134) :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℕ instMulNat 2 q47) _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q54 _ (fun i => Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i))))))
          (@Transfer.Prog.models_empty q134.stage) q156 :); have q158 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => Fin (Nat.cast 2 * q45
          (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) (@Transfer.Prog.models_empty q134.stage) q158 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q8 (q11.run (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run i)))))))) (@Transfer.Prog.models_empty q134.stage) (Rep.reidx q160 q134) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q74 (q113.run (q125.run (q131.run
          (q134.run i))))) (@Transfer.Prog.models_empty q134.stage) (Rep.reidx q162 q134) :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Block _
          (fun i => Fin (q74 (q113.run (q125.run (q131.run (q134.run i)))))) (@Transfer.Prog.models_empty q134.stage) q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool)
          (@Transfer.Prog.models_empty q134.stage) (@Transfer.tr_std q134.stage Type Bool) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q76 (q113.run (q125.run (q131.run (q134.run i)))))
          (@Transfer.Prog.models_empty q134.stage) (Rep.reidx q167 q134) :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q76
          (q113.run (q125.run (q131.run (q134.run i)))))) q166 q169 :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i =>
          Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i)))))) q165 q171 :); have q173 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Dot _
          (fun i => Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i)))))) (@Transfer.Prog.models_empty q134.stage) q173 :); have q175 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q174 (@Transfer.tr_std q134.stage Type Bool) :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (Packet Dot) _ (fun i => Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) q161 q176 :); have q178 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q177 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q179 _ (fun i => q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run
          (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) (@Transfer.Prog.models_empty q134.stage) q178 :); have q182 := (Rep.reidx (Rep.reidx (Rep.reidx q181 q125) q131) q134 :);
          have q183 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ breadth _ (fun i => q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) (@Transfer.Prog.models_empty q134.stage) q182 :);
          have q184 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Throw _ (fun i => Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))))) (@Transfer.Prog.models_empty q134.stage) q184 :); have q187 := (Rep.reidx (Rep.reidx (Rep.reidx q186 q125) q131) q134 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i =>
          q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) (@Transfer.Prog.models_empty q134.stage) q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q188
          (@Transfer.tr_std q134.stage ℕ 1) :); have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat height 1) _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q16
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - 1) (@Transfer.Prog.models_empty q134.stage) q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q191
          (@Transfer.tr_std q134.stage ℕ 1) :); have q193 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => q16
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - 1 + 1) (@Transfer.Prog.models_empty q134.stage) q193 :); have q195 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q194 :);
          have q196 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Level _ (fun i => Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - 1 + 1)) (@Transfer.Prog.models_empty q134.stage) q195 :);
          have q198 := (Rep.reidx (Rep.reidx (Rep.reidx q197 q125) q131) q134 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _ (fun i => q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))
          (@Transfer.Prog.models_empty q134.stage) q198 :); have q200 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Jog _ (fun i => Fin (q18 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run i)))))))) q196 q200 :); have q202 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q201 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Level Jog) _
          (fun i => Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) q185 q202 :); have q204 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Rain _ (fun i => Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run i)))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) q180 q204 :); have q206 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q205 :);
          have q208 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q207 _ (fun i => (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin
          (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - 1 + 1) × Fin
          (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) q159 q206 :); have q209 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q208 :); have q211 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ q210 _ (fun i => Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run
          (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) q159 q209 :); have q212 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q211 :);
          have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Ω _ (fun i => Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run i)))))))) (@Transfer.Prog.models_empty q134.stage) q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q133 _ q135 q213 q136 :); have q215 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q214 :); let q216 := (ProdObj Ω q133 :); have q217 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q216 _ (fun i => (Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run
          (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) × q135 i) q152 q215 :); have q218 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q217 :);
          let q220 := (HEquiv q151 q216 :); have q385 := (fun (q219 : NSA.Obj.El q220) (q221 : Reidx q134.stage) (q222 : (i : ShelfModel.Sample) → (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q2 (q6.run
          (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → Fin (Nat.cast 2 * q45 (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run
          (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run i))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) × q135 (q221.run i)) (q223 : Rep q221.stage q219 q222) => have q224 := (Rep.reidx
          (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx q118 q113) q125) q131) q134) q221 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q11.run (q43.run
          (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))))) (@Transfer.Prog.models_empty q221.stage) q224 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q225
          (@Transfer.tr_std q221.stage Type Bool) :); have q227 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q226 :); have q228 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q145 _ (fun i => q2 (q6.run (q11.run
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool) (@Transfer.Prog.models_empty q221.stage) q227 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q145 _ (fun i => q2 (q6.run
          (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool) q228 q227 :); have q230 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q229 :); have q334 := (Rep.reidx
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q49 q72) q113) q125) q131) q134) q221 :);
          have q383 : (∀ (q231 : NSA.Obj.El (HPerm q145)) (q232 : Reidx q221.stage) (q233 : (i : ShelfModel.Sample) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) → Bool) ≃ (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool)), Rep q232.stage (α := fun (i : ShelfModel.Sample) => (q2 (q6.run (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) ≃ (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) → Bool)) q231 q233 → Transfer.Tr q232.stage (∀ (x : NSA.Obj.El q151), ifst (HEquiv.eval q219 (HEquiv.eval (relay q231) x)) = HEquiv.eval (every D (every D (perform k q231))) (ifst (HEquiv.eval q219 x))) fun
            (i : ShelfModel.Sample) => ∀ (y : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) → Bool) × Bool), Eq (α := Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) ((DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) × q135 (q221.run (q232.run i))) (α := Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run i)))))))))) → Bool) × Bool) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) × q135 (q221.run (q232.run i))) (q222 (q232.run i)) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) (Equiv.prodCongr
            (q233 i) (Equiv.refl Bool))) y : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) → Bool) × Bool)).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) (DFunLike.coe (F := (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))) (β := fun (x : Fin
            (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8
            (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) => Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast
            (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))) (Local.echo (n := q48 (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run i)))))))) (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) (Function.Embedding.trans (q126 (q131.run (q134.run
            (q221.run (q232.run i))))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1
                                                                                         ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run
                                                                                         (q221.run (q232.run i)))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))), q132 (q134.run (q221.run
                                                                                         (q232.run i)))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
            ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))), q132 (q134.run (q221.run (q232.run i)))⟩ }) (q233 i)))
            (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))))) : (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin
            (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast
            (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run i)))))))))) × q135 (q221.run (q232.run i))) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast
            (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) × q135 (q221.run (q232.run i))) (q222 (q232.run i)) y).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin
            (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))) := (fun (q231 : NSA.Obj.El (HPerm q145)) (q232 : Reidx q221.stage) (q233 : (i : ShelfModel.Sample) → (q2 (q6.run (q11.run (q43.run
          (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) ≃ (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool))
          (q234 : Rep q232.stage q231 q233) => have q235 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))
          (@Transfer.Prog.models_empty q232.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q138 q131) q134) q221) q232) :); have q236 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q235 :);
          have q237 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin lanes) _ (fun i => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) (@Transfer.Prog.models_empty q232.stage) q236 :);
          have q238 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))) (@Transfer.Prog.models_empty q232.stage)
          (@Rep.reidx _ q4 _ I _ q224 q232) :); have q239 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q238 (@Transfer.tr_std q232.stage Type Bool) :); have q240 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q145 _ (fun i => q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool)
          (@Transfer.Prog.models_empty q232.stage) q240 :); have q242 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q241 (@Transfer.tr_std q232.stage Type Bool) :); have q243 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q242 :); have q244 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj q145 Bit) _ (fun i => (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))))) → Bool) × Bool) q237 q243 :); have q245 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q244 :); let q327 : (NSA.Obj.El (HPerm q210)) := (every D (perform k q231) :); let q328 := (every D q327 :);
          let q330 := (echo (place k) q231 :); have q344 := (Rep.reidx (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k q126 q127 q131) q134) q221) q232 :);
          have q381 : (∀ (q246 : NSA.Obj.El q151) (q247 : Reidx q232.stage) (q248 : (i : ShelfModel.Sample) → Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool), Rep q247.stage (α := fun (i : ShelfModel.Sample) => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) q246 q248 → Transfer.Tr q247.stage (ifst
            (HEquiv.eval q219 (HEquiv.eval (relay q231) q246)) = HEquiv.eval q328 (ifst (HEquiv.eval q219 q246))) fun (i : ShelfModel.Sample) => Eq (α := (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
            (x : PUnit.{1}) => Type) PUnit.unit (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat
            (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (q135 (q221.run (q232.run (q247.run i))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast
            (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (α := Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2
            (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) => (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8
            (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (q222 (q232.run (q247.run i))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2
            (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) => Fin (q50 (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) (Equiv.arrowCongr
            (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.prodCongr (q233 (q247.run i)) (Equiv.refl Bool))) (q248 i) : Fin (q50 (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool))).1.1.2) ((Sigma.mk
            (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (q135 (q221.run (q232.run
            (q247.run i))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat
            (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (α := Fin (q50 (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) (β := fun
            (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))))) → Bool) × Bool) => (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat
            (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (q222 (q232.run (q247.run i))) (DFunLike.coe (F := (Fin (q50
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))))) (Equiv.prodCongr (q233 (q247.run i)) (Equiv.refl Bool))) (q248 i) : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool))).2.1 : (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) =>
            Type).snd (β := fun (x : PUnit.{1}) => Type) × ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Fin
            (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (q135 (q221.run (q232.run (q247.run i))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (α := Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) => (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run
            (q247.run i)))) (q222 (q232.run (q247.run i))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run
            (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.prodCongr (q233 (q247.run i)) (Equiv.refl Bool))) (q248 i) : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool))).1.1.2) (DFunLike.coe (F := (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Fin (Nat.cast (OfNat.ofNat
            (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast
            (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Local.echo (I := q2 (q6.run
            (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (n := q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))
            (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (⟨OfNat.ofNat
                                                                                                    (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit
                                                                                                    (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
                                                                                                    (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run
            (q247.run i)))) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))))) → Bool) × Bool) => (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat
            (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (q222 (q232.run (q247.run i)))
            (q248 i)).1).1.1.1.2 ≃ (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
            (x : PUnit.{1}) => Type) PUnit.unit (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat
            (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Equiv.arrowCongr
            (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))))))) (Local.echo (I := q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (n := q48 (q72.run (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (q126 (q131.run
            (q134.run (q221.run (q232.run (q247.run i)))))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun
                                        (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run
                                        (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
            (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin
            (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i)))))))))))))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin
            (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (β := fun (x : Fin (q50 (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) => (Fin
            (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (q222 (q232.run (q247.run i))) (q248 i)).1).1.1.2) (β := fun (x : (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Fin (Nat.cast (OfNat.ofNat
            (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast
            (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Local.echo (I := q2 (q6.run
            (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (n := q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))
            (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (⟨OfNat.ofNat
                                                                                                    (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit
                                                                                                    (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
                                                                                                    (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run
            (q247.run i)))) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))))) → Bool) × Bool) => (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat
            (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (q222 (q232.run (q247.run i)))
            (q248 i)).1).1.1.1.2) => (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
            (x : PUnit.{1}) => Type) PUnit.unit (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat
            (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Equiv.arrowCongr
            (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))))))) (Local.echo (I := q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (n := q48 (q72.run (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (q126 (q131.run
            (q134.run (q221.run (q232.run (q247.run i)))))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun
                                        (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run
                                        (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
            (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin
            (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i)))))))))))))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin
            (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (β := fun (x : Fin (q50 (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) => (Fin
            (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (q222 (q232.run (q247.run i))) (q248 i)).1).1.1.2) (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Fin (Nat.cast (OfNat.ofNat
            (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast
            (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Local.echo (I := q2 (q6.run
            (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (n := q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))
            (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (⟨OfNat.ofNat
                                                                                                    (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit
                                                                                                    (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
                                                                                                    (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run
            (q247.run i)))) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))))) → Bool) × Bool) => (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat
            (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (q222 (q232.run (q247.run i)))
            (q248 i)).1).1.2 (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun
            (x : PUnit.{1}) => Type) PUnit.unit (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat
            (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Equiv.arrowCongr
            (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))))))) (Local.echo (I := q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (n := q48 (q72.run (q113.run (q125.run (q131.run
            (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (q126 (q131.run
            (q134.run (q221.run (q232.run (q247.run i)))))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun
                                        (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run
                                        (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
            (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin
            (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i)))))))))))))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin
            (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (β := fun (x : Fin (q50 (q72.run
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) => (Fin
            (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
            (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (q222 (q232.run (q247.run i))) (q248 i)).1).2 : (Sigma.mk (β := fun
            (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type))) => ρ.fst (β := fun
            (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)).fst (β := fun
            (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun (x : PUnit.{1}) => Type)) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × Type) => Type).snd (β := fun
            (x : PUnit.{1}) => Type) ≃ ρ.snd (β := fun (x : (_ : PUnit.{1}) × Type) => Type)) (Sigma.mk (β := fun (x : (_ : PUnit.{1}) × Type) => Type) (Sigma.mk (β := fun (x : PUnit.{1}) => Type) PUnit.unit (Fin (Nat.cast (OfNat.ofNat
            (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast
            (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45
            (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Local.echo (I := q2 (q6.run
            (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (n := q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))
            (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76
            (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) => (⟨OfNat.ofNat
                                                                                                    (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit
                                                                                                    (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
                                                                                                    (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))), q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
            (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run
            (q247.run i)))) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
            (q232.run (q247.run i))))))))))) → Bool) × Bool) => (Fin (Nat.cast (OfNat.ofNat (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast (OfNat.ofNat
            (nat_lit 2)) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
            (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin
            (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - OfNat.ofNat
            (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) (q222 (q232.run (q247.run i)))
            (q248 i)).1).1.1.2)) := (fun (q246 : NSA.Obj.El q151) (q247 : Reidx q232.stage) (q248 : (i : ShelfModel.Sample) → Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run
          (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool) (q249 : Rep q247.stage q246 q248) => let q250 := (HEquiv.eval q219 (HEquiv.eval (relay q231) q246) :);
          have q251 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q247.stage) (@Transfer.tr_std q247.stage ℕ (Nat.cast 2)) :); have q252 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q47 _ (fun i => q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) q251 (@Rep.reidx _ _ _ q47 _ (@Rep.reidx _ _ _ q47 _ (@Rep.reidx _ _ _ q47 _ (Rep.reidx
          (Rep.reidx q154 q131) q134) q221) q232) q247) :); have q253 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 q47) _ q252 :); have q254 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q54 _
          (fun i => Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (@Transfer.Prog.models_empty q247.stage) q253 :); have q255 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q254 :); have q256 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))
          (@Transfer.Prog.models_empty q247.stage) q255 :); have q257 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ R _ (fun i => q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))))) (@Transfer.Prog.models_empty q247.stage) (@Rep.reidx _ q4 _ R _ (@Rep.reidx _ q4 _ R _ (@Rep.reidx _ q4 _ R _ (Rep.reidx q160 q134) q221) q232) q247) :); have q258 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ repeats _ (fun i => q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) (@Transfer.Prog.models_empty q247.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (Rep.reidx q162 q134) q221) q232) q247) :); have q259 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q258 :); have q260 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Block _ (fun i => Fin (q74 (q113.run (q125.run
          (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (@Transfer.Prog.models_empty q247.stage) q259 :); have q261 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool)
          (@Transfer.Prog.models_empty q247.stage) (@Transfer.tr_std q247.stage Type Bool) :); have q262 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))) (@Transfer.Prog.models_empty q247.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q167 q134) q221) q232) q247) :); have q263 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Fin ρ.2) _ _ q262 :); have q264 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) q261 q263 :);
          have q265 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q264 :); have q266 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run (q247.run i))))))))) q260 q265 :); have q267 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q266 :); have q268 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Dot _ (fun i => Fin (q74 (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (@Transfer.Prog.models_empty q247.stage) q267 :);
          have q269 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q268 (@Transfer.tr_std q247.stage Type Bool) :); have q270 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q269 :);
          have q271 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet Dot) _ (fun i => Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) q257 q270 :); have q272 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q271 :); have q273 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q179 _ (fun i =>
          q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) (@Transfer.Prog.models_empty q247.stage) q272 :); have q274 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ breadth _ (fun i => q14 (q43.run
          (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) (@Transfer.Prog.models_empty q247.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q182 q221) q232) q247) :);
          have q275 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q274 :); have q276 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Throw _ (fun i => Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i))))))))))) (@Transfer.Prog.models_empty q247.stage) q275 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q16 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run (q247.run i)))))))))) (@Transfer.Prog.models_empty q247.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q187 q221) q232) q247) :); have q278 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q277 (@Transfer.tr_std q247.stage ℕ 1) :); have q279 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat height 1) _ q278 :); have q280 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1) (@Transfer.Prog.models_empty q247.stage) q279 :);
          have q281 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q280 (@Transfer.tr_std q247.stage ℕ 1) :); have q282 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q281 :);
          have q283 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1)
          (@Transfer.Prog.models_empty q247.stage) q282 :); have q284 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q283 :); have q285 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Level _ (fun i => Fin (q16 (q43.run
          (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1)) (@Transfer.Prog.models_empty q247.stage) q284 :); have q286 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _
          (fun i => q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) (@Transfer.Prog.models_empty q247.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ q198 q221) q232) q247) :); have q287 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q286 :); have q288 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Jog _ (fun i => Fin (q18 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) q285 q287 :); have q289 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q288 :); have q290 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (ProdObj Level Jog) _ (fun i => Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i))))))))))) q276 q289 :); have q291 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q290 :); have q292 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Rain _ (fun i => Fin (q14
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) q273 q291 :); have q293 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q292 :);
          have q294 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q207 _ (fun i => (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run
          (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run (q247.run i))))))))))) q256 q293 :); have q295 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q294 :); have q296 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q210 _ (fun i => Fin
          (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin
          (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) q256 q295 :); have q297 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q296 :); have q298 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ Ω _ (fun i => Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))))) (@Transfer.Prog.models_empty q247.stage) q297 :); have q299 := (Rep.reidx (Rep.reidx (Rep.reidx q136 q221) q232) q247 :); have q300 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q133 _ (fun i => q135
          (q221.run (q232.run (q247.run i)))) q298 q299 :); have q301 := (@HEquiv.eval._proof_1 q151 q216 q219 (HEquiv.eval (relay q231) q246) :); have q302 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q50
          (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) (@Transfer.Prog.models_empty q247.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
          (Rep.reidx q138 q131) q134) q221) q232) q247) :); have q303 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q302 :); have q304 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin lanes) _ (fun i => Fin (q50 (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) (@Transfer.Prog.models_empty q247.stage) q303 :); have q305 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q11.run
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (@Transfer.Prog.models_empty q247.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q224 q232) q247) :);
          have q306 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q305 (@Transfer.tr_std q247.stage Type Bool) :); have q307 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q306 :);
          have q308 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q145 _ (fun i => q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool)
          (@Transfer.Prog.models_empty q247.stage) q307 :); have q309 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q308 (@Transfer.tr_std q247.stage Type Bool) :); have q310 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 × ρ.2) _ _ q309 :); have q311 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj q145 Bit) _ (fun i => (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))))) → Bool) × Bool) q304 q310 :); have q312 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q311 :); have q313 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q151 _ (fun i => Fin (q50 (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool)
          (@Transfer.Prog.models_empty q247.stage) q312 :); have q314 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q216 _ (fun i => (Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))) q313 (@Transfer.Prog.rep_readType _ _ _ _ _ q300) :);
          have q315 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q220 _ q219 _ (fun i => q222 (q232.run (q247.run i))) q314 (@Rep.reidx _ q220 _ q219 _ (@Rep.reidx _ q220 _ q219 q222 q223 q232) q247) :);
          have q316 := (@HEquiv.eval._proof_1 q151 q151 (relay q231) q246 :); have q317 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i)))))))))))) q302 (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q224 q232) q247) :); have q318 := (Transfer.Prog.models_push _ (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm q145) _ q231 _ (fun i =>
          q233 (q247.run i)) q317 (Rep.reidx q234 q247) :); have q319 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 I lanes q231) _ q318 :); have q320 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q151 _ (fun i => Fin (q50
          (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))))) → Bool) × Bool) q313 q312 :); have q321 := (@Transfer.Prog.models_push q247.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q151 q151) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q151) q151) (relay q231) (fun i => ⟨⟨PUnit.unit, Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool⟩, Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.prodCongr (q233 (q247.run i)) (Equiv.refl Bool))) q320 q319 :); have q322 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) q151 _ q246 _ q248 q321 q249 :); have q323 := (@Transfer.Prog.models_push q247.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q151 (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q220 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q151) q216) q219) (HEquiv.eval
          (relay q231) q246) (fun i => ⟨⟨⟨PUnit.unit, Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i))))))))))) → Bool) × Bool⟩, (Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run (q247.run i))))))))))) × q135 (q221.run (q232.run (q247.run i)))⟩, q222 (q232.run (q247.run i))⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run (q247.run i))))))))))) (Equiv.prodCongr (q233 (q247.run i)) (Equiv.refl Bool))) (q248 i)) q315 (Transfer.Prog.rep_read _ _ _ _ _ q316 _ q322) :); have q324 := (@Transfer.Prog.models_push q247.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q216 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty Ω) q133) q250 (fun i =>
          ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))))⟩, q135 (q221.run (q232.run (q247.run i)))⟩) (fun i => DFunLike.coe (q222 (q232.run (q247.run i))) (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i))))))))))) (Equiv.prodCongr (q233 (q247.run i)) (Equiv.refl Bool))) (q248 i))) q300 (Transfer.Prog.rep_read _ _ _ _ _ q301 _ q323) :); have q325 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ifst._proof_1 Ω q133 q250) _ q324 :); have q329 := (@HEquiv.eval._proof_1 q326 q326 q328 (ifst (HEquiv.eval q219 q246)) :); have q331 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509600000) _ (fun i => q14
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) q273 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q182 q221) q232) q247) :);
          have q332 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509400000) _ (fun i => q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) q331 (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q187 q221) q232) q247) :); have q333 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509050000) _ (fun i => q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i)))))))))) q332 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q198 q221) q232) q247) :); have q335 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Dot _ (fun i => Fin (q74
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) q305 q267 :);
          have q336 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ J _ (fun i => q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) q335 (Rep.reidx (Rep.reidx q334 q232) q247) :);
          have q338 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin J) _ (fun i => Fin (q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) (@Transfer.Prog.models_empty q247.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q247.stage) (Rep.reidx (Rep.reidx q334 q232) q247))) :); have q339 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ I _ (fun i => q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) q338 (Rep.reidx (@Rep.reidx _ q4 _ I _ q224 q232) q247) :);
          have q340 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q339 :); have q341 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q121 _ (fun i => Fin (q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run (q247.run i))))))))) × q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (@Transfer.Prog.models_empty q247.stage) q340 :);
          have q342 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) q341 q265 :);
          have q343 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Dot _ (fun i => Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i))))))))) q342 q267 :); have q345 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bank _ (fun i => Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) q341 q263 :); have q346 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Pairing _ (fun i => Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) q345 q265 :);
          have q347 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch q121 Bank) _ k _ (fun i => q126 (q131.run (q134.run (q221.run (q232.run (q247.run i)))))) q346 (Rep.reidx q344 q247) :);
          have q348 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) (@Transfer.Prog.models_empty q247.stage)
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q167 q134) q221) q232) q247) :); have q349 := (Transfer.Prog.rep_read _ _ _ _ _ active._proof_2 _ q348 :);
          have q350 := (@Transfer.Prog.models_push q247.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch Bank Pairing) (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch q121 Bank) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q121) Bank) Pairing) k) active (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) × q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))⟩, Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))⟩, Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))⟩, q126 (q131.run (q134.run (q221.run (q232.run (q247.run i)))))⟩) (fun i =>
          { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩ }) q347 q349 :); have q351 := (Transfer.Prog.rep_read _ _ _ _ _
          (@thenPatch._proof_1 q121 Bank Pairing k active) _ q350 :); have q352 := (@Transfer.Prog.models_push q247.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch q121 Pairing) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q121) Pairing) Dot) (thenPatch k active)
          (fun i => ⟨⟨⟨PUnit.unit, Fin (q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) × q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))))⟩, Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))⟩, Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))⟩) (fun i => Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩ }) q343 q351 :); have q355 := (fun
          (q353 : ShelfModel.Sample) => q132 (q134.run (q221.run (q232.run (q247.run q353)))) :); have q356 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509700000) _ (fun i => q74 (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i)))))))) q348 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q162 q134) q221) q232) q247) :); have q357 := (@Transfer.Prog.models_assumeProof q247.stage
          ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000))
          (QN 509700000)) pointPatch._proof_3 (fun i => ⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩) q355 q356 :); have q358 := (Transfer.Prog.rep_read _ _ _ _ _ pointPatch._proof_4 _ q357 :); have q359 := (@Transfer.Prog.models_push q247.stage
          ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ↪ ρ.1.2)) (fun ρ => ρ.1.1.2 ↪ ρ.1.2) (Patch Pairing Dot) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ↪ ρ.1.2)
          (Patch q121 Pairing) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q121) Pairing) Dot) (thenPatch k active)) pointPatch (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) × q2 (q6.run (q11.run
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))⟩, Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))⟩, Fin (q74 (q113.run (q125.run
          (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))⟩, Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩ }⟩) (fun i =>
          { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
              (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) q352 q358 :); have q360 := (@Transfer.Prog.models_push q247.stage
          ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Fin ρ.2 × ρ.1.1.2 ↪ ρ.1.2) (FieldPatch J I Dot) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) Dot) J) (place k) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run (q247.run i)))))))))))⟩, Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))⟩, q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))⟩) (fun i => Function.Embedding.trans (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩ }) { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run
                                     (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) q336 (Transfer.Prog.rep_read _ _ _ _ _ q337 _ q359) :);
          have q361 := (Transfer.Prog.models_push _ (fun ρ => (ρ.1.1.1.2 → Bool) ≃ (ρ.1.1.1.2 → Bool)) (HPerm q145) _ q231 _ (fun i => q233 (q247.run i)) q360 (Rep.reidx q234 q247) :); have q362 := (Transfer.Prog.rep_read _ _ _ _ _
          (@echo._proof_1 I Dot J (place k) q231) _ q361 :); have q363 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Dot _ (fun i => Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) q257 q267 :); have q364 := (@Transfer.Prog.models_push q247.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
          (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm (Packet Dot)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty R) Dot) q330 (fun i =>
          ⟨⟨PUnit.unit, q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))⟩, Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin
          (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))⟩) (fun i => Local.echo (Function.Embedding.trans (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩ }) { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run
                                     (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i))) q363 q362 :);
          have q365 := (Transfer.Prog.rep_read _ _ _ _ _ (@align._proof_1 Dot R q330) _ q364 :); have q366 := (@Transfer.Prog.models_push q247.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => ρ.1.1.1.2 ≃ ρ.1.1.1.2)
          (HPerm q179) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
          (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q179) (QN 509600000)) (QN 509400000)) (QN 509050000)) (align q330) (fun i => ⟨⟨⟨⟨PUnit.unit, q8 (q11.run (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run (q247.run i)))))))) → Bool⟩, q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))⟩, q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))⟩, q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))⟩) (fun i => Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Local.echo (Function.Embedding.trans (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩ }) { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run
                                     (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) q333 q365 :);
          have q367 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stock.repeatOn._proof_1 q179 (align q330)) _ q366 :); have q368 := (@Transfer.Prog.models_push q247.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm q207)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q207) (perform k q231) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q45 (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))⟩, (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i))))))))))⟩) (fun i => Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Local.echo
          (Function.Embedding.trans (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run (q247.run i)))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76 (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run (q247.run i)))))))⟩ }) { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run (q125.run
                                                                   (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨⟨⟨PUnit.unit, q76
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233
          (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))))) q294 q367 :); have q369 := (Transfer.Prog.rep_read _ _ _ _ _ (@every._proof_1 D q207
          (perform k q231)) _ q368 :); have q370 := (@Transfer.Prog.models_push q247.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm q210) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q210) q327 (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))⟩, Fin
          (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin
          (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))
          (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))) (Local.echo (Function.Embedding.trans (Function.Embedding.trans
          (q126 (q131.run (q134.run (q221.run (q232.run (q247.run i)))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩ }) { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run
                                     (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))))))) q296 q369 :); have q371 := (Transfer.Prog.rep_read _ _ _ _ _ (@every._proof_1 D q210 q327) _ q370 :); have q372 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q326 _ (fun i => Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))))) (@Transfer.Prog.models_empty q247.stage) q297 :); have q373 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q326 _ (fun i => Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) q372 q297 :); have q374 := (@Transfer.Prog.models_push q247.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q326 q326) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q326) q326) q328
          (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))))⟩, Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))))⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast 2 * q45
          (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))))) (Local.echo (Function.Embedding.trans (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run (q247.run i)))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩ }) { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
                                                                                                 (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run
                                                                                                 (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))))))) q373 q371 :); have q375 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q151 q216 q219 q246) _
          (@Transfer.Prog.models_push _ _ _ q151 _ q246 _ q248 q315 q249) :); have q376 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q133 _ (fun i => q135 (q221.run (q232.run (q247.run i)))) q372 q299 :);
          have q377 := (@Transfer.Prog.models_push q247.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj q326 q133) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q326) q133) (HEquiv.eval q219 q246) (fun i => ⟨⟨PUnit.unit, Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))⟩, q135 (q221.run (q232.run (q247.run i)))⟩) (fun i => DFunLike.coe (q222 (q232.run (q247.run i))) (q248 i)) q376 q375 :);
          have q378 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q326 q133 (HEquiv.eval q219 q246)) _ q377 :); have q379 := (@Transfer.Prog.models_push q247.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ =>
          ρ.1.1.2) q326 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q326 q326) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty q326) q326) q328) (ifst (HEquiv.eval q219 q246)) (fun i => ⟨⟨⟨PUnit.unit, Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin
          (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin
          (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))⟩, Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) → Fin (q74 (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run (q247.run i)))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i))))))))))⟩, Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.arrowCongr (Equiv.refl (Fin
          (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run (q247.run i)))))))))))) (Local.echo (Function.Embedding.trans (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))) { toFun := fun i_1 => (false, i_1), inj' := active._proof_3 ⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩ }) { toFun := fun x => (⟨0, pointPatch._proof_1 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run
                                     (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩⟩, x), inj' := pointPatch._proof_7 ⟨⟨⟨PUnit.unit, q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run
          (q247.run i)))))))⟩, q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))⟩, q132 (q134.run (q221.run (q232.run (q247.run i))))⟩ }) (q233 (q247.run i)))) (Equiv.refl (Fin (q14 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i)))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))) - 1 + 1) × Fin (q18 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run (q247.run i))))))))))))))⟩) (fun i => (DFunLike.coe (q222 (q232.run (q247.run i))) (q248 i)).1) q374 q378 :); (Transfer.tr_eq _ _ (ifst q250) (HEquiv.eval q328 (ifst
          (HEquiv.eval q219 q246))) _ _ q325 (Transfer.Prog.rep_read _ _ _ _ _ q329 _ q379) :) :); (@Transfer.tr_all q232.stage q151 (fun i => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2
          (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) (fun x => ifst (HEquiv.eval q219 (HEquiv.eval (relay q231) x)) = HEquiv.eval q328 (ifst
          (HEquiv.eval q219 x))) (fun (i : ShelfModel.Sample) (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run i)))))))))) → Bool) × Bool) => Eq (α := Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))))) ((DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))))) × q135 (q221.run (q232.run i))) (α := Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run i)))))))))) → Bool) × Bool) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))))) × q135 (q221.run (q232.run i))) (q222 (q232.run i)) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) (Equiv.prodCongr (q233 i)
          (Equiv.refl Bool))) x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))))) → Bool) × Bool)).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))))) (DFunLike.coe (F := (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))) (β := fun (x : Fin
          (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8
          (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) => Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))) (Local.echo (n := q48 (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run (q232.run i)))))))) (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) (Function.Embedding.trans (q126 (q131.run (q134.run (q221.run
          (q232.run i))))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk
                                                                             (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run
                                                                             (q232.run i)))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))), q132 (q134.run (q221.run
                                                                             (q232.run i)))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))), q132 (q134.run (q221.run (q232.run i)))⟩ }) (q233 i))) (Equiv.refl (Fin (q14 (q43.run
          (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat
          (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))))) : (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin
          (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45
          (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run
          (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run (q232.run i)))))))))) × q135 (q221.run (q232.run i))) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q2 (q6.run (q11.run (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) → Fin (q74 (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))))) × q135 (q221.run (q232.run i))) (q222 (q232.run i)) x).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i)))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run
          (q232.run i))))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))) → Bool) × Fin (q14 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i)))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin
          (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run (q232.run i))))))))))) q245 q381 :) :); (@Transfer.tr_all q221.stage (HPerm q145) (fun i => (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run i))))))))) → Bool) ≃ (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool)) (fun p => ∀ (x : NSA.Obj.El q151), ifst (HEquiv.eval q219 (HEquiv.eval
          (relay p) x)) = HEquiv.eval (every D (every D (perform k p))) (ifst (HEquiv.eval q219 x))) (fun (i : ShelfModel.Sample) (p : (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))))) → Bool) ≃ (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool)) => ∀ (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool) × Bool), Eq (α := Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74
          (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))))) ((DFunLike.coe (α := Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))))) → Bool) × Bool) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat
          (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) × q135 (q221.run i)) (q222 i) (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run i))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool) × Bool) => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q2 (q6.run
          (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))))
          (Equiv.prodCongr p (Equiv.refl Bool))) x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))))) → Bool) × Bool)).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat
          (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) (DFunLike.coe (F := (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74
          (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat
          (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))))) (β := fun (x : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74
          (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))))) => Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat
          (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run i))))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))))) (Local.echo (n := q48 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run
          (q125.run (q131.run (q134.run (q221.run i))))))) (Function.Embedding.trans (q126 (q131.run (q134.run
          (q221.run i)))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run
          (q131.run (q134.run (q221.run i))))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun
                                                        (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) (q74 (q113.run (q125.run (q131.run
                                                        (q134.run (q221.run i)))))), q132 (q134.run (q221.run i))⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) (q74 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))), q132 (q134.run (q221.run i))⟩ }) p)) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run (q221.run i)))))))))))) : (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run
          (q131.run (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i)))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run i)))))))))) (DFunLike.coe (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat
          (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))))) × q135 (q221.run i)) (q222 i) x).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run i))))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run
          (q221.run i)))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run (q221.run i)))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run i)))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run (q221.run i))))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run (q221.run i)))))))))) q230 q383 :) :); have q386 := (@Transfer.tr_ex q134.stage q220 (fun i => (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) ≃ (Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast 2 * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - 1 + 1) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run i)))))))) × q135 i) (fun e => ∀ (p : NSA.Obj.El (HPerm q145)) (x : NSA.Obj.El q151), ifst (HEquiv.eval e (HEquiv.eval (relay p) x)) = HEquiv.eval (every D (every D (perform k p))) (ifst
          (HEquiv.eval e x))) (fun (i : ShelfModel.Sample) (e : (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8
          (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run
          (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run i)))))))) × q135 i) => ∀ (p : (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) ≃ (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))))) → Bool)) (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool), Eq (α := Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))))
          ((DFunLike.coe (α := Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) (β := fun (x : Fin (q50 (q72.run
          (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run
          (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) × q135 i) e (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run
          (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run i)))))))) → Bool) × Bool) => Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool)
          (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) (Equiv.prodCongr p (Equiv.refl Bool))) x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run
          (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool)).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run
          (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run
          (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat
          (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) (DFunLike.coe (F := (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin
          (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat
          (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin
          (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat
          (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))))) (β := fun (x : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin
          (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run
          (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) => Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run
          (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
          (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45
          (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl
          (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))))) (Local.echo (n := q48 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run
          (q131.run (q134.run i)))))) (Function.Embedding.trans (q126 (q131.run (q134.run i))) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run (q134.run i)))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run (q134.run i)))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i)))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1
                                                                                                       ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run
                                                                                                       (q131.run (q134.run i)))))) (q74 (q113.run (q125.run (q131.run (q134.run i))))), q132 (q134.run i)⟩⟩, x), inj' := pointPatch._proof_7
                                                                                                       ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run
          (q131.run (q134.run i)))))) (q74 (q113.run (q125.run (q131.run (q134.run i))))), q132 (q134.run i)⟩ }) p)) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run
          (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))))))) : (Fin (Nat.cast (nat_lit 2) * q45 (q72.run
          (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin
          (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run
          (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45
          (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))))
          (DFunLike.coe (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))))) → Bool) × Bool) => (Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run
          (q134.run i)))))))) × q135 i) e x).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) → (q8
          (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) → Fin (q74 (q113.run (q125.run (q131.run (q134.run i))))) × Bool × Fin (q76 (q113.run (q125.run (q131.run (q134.run i))))) → Bool) × Fin (q14 (q43.run
          (q72.run (q113.run (q125.run (q131.run (q134.run i))))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run (q134.run i)))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run
          (q125.run (q131.run (q134.run i))))))))) q218 q385 :); have q387 := (Transfer.tr_and _ _ _ _ (Transfer.tr_nonempty _ _ q136) q386 :); (Transfer.tr_and _ _ _ _ q137 q387 :) :); have q389 := (@Transfer.tr_ex q131.stage q4 (fun i =>
          Type) (fun (Z : Obj) => HFinite Z ∧ Nonempty (NSA.Obj.El Z) ∧ ∃ (e : NSA.Obj.El (HEquiv q151 (ProdObj Ω Z))), ∀ (p : NSA.Obj.El (HPerm q145)) (x : NSA.Obj.El q151), ifst (HEquiv.eval e (HEquiv.eval (relay p) x)) = HEquiv.eval
          (every D (every D (perform k p))) (ifst (HEquiv.eval e x))) (fun (i : ShelfModel.Sample) (Z : Type) => Finite Z ∧ Nonempty Z ∧ ∃ (e : (Fin (q50 (q72.run (q113.run (q125.run (q131.run i))))) → (q2 (q6.run (q11.run (q43.run (q72.run
          (q113.run (q125.run (q131.run i))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → (q8 (q11.run
          (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
          (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) × Z), ∀ (p : (q2 (q6.run
          (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) → Bool) ≃ (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) → Bool)) (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run i))))) → (q2
          (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) → Bool) × Bool), Eq (α := Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run
          (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run i)))) → Bool) × Fin (q14 (q43.run
          (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
          (q131.run i))))))) ((DFunLike.coe (α := Fin (q50 (q72.run (q113.run (q125.run (q131.run i))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) → Bool) × Bool) (β := fun (x : Fin (q50 (q72.run
          (q113.run (q125.run (q131.run i))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run
          (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run
          (q72.run (q113.run (q125.run (q131.run i))))))) × Z) e (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run i))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
          (q131.run i))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run (q131.run i))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run
          (q113.run (q125.run (q131.run i))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) → Bool) × Bool) => Fin (q50 (q72.run (q113.run (q125.run (q131.run i))))) → (q2 (q6.run (q11.run (q43.run
          (q72.run (q113.run (q125.run (q131.run i))))))) → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run i))))))) (Equiv.prodCongr p (Equiv.refl Bool))) x : Fin (q50 (q72.run (q113.run
          (q125.run (q131.run i))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) → Bool) × Bool)).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run
          (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run
          (q72.run (q113.run (q125.run (q131.run i))))))) (DFunLike.coe (F := (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
          (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run
          (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
          (q131.run i))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run
          (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run
          (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))))) (β := fun (x : Fin (Nat.cast (nat_lit 2) * q45 (q72.run
          (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run
          (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat
          (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) => Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run
          (q113.run (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run i)))) → Bool) × Fin (q14
          (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
          (q131.run i))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
          (q131.run i))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))))) (Local.echo (n := q48 (q72.run (q113.run (q125.run (q131.run i))))) (Function.Embedding.trans
          (β := Bool × Fin (q76 (q113.run (q125.run (q131.run i))))) (Function.Embedding.trans (q126 (q131.run i)) { toFun := fun (i_1 : Fin (q76 (q113.run (q125.run (q131.run i))))) => (false, i_1), inj' := active._proof_3 (Sigma.mk
          (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run i))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run i))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun
                                                                                                      (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run i))))) (q74
                                                                                                      (q113.run (q125.run (q131.run i)))), q132 i⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
          (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run i))))) (q74 (q113.run (q125.run (q131.run i)))), q132 i⟩ }) p)) (Equiv.refl (Fin (q14 (q43.run (q72.run (q113.run (q125.run
          (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))))))) : (Fin (Nat.cast
          (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74
          (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
          (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin
          (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run
          (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run
          (q72.run (q113.run (q125.run (q131.run i)))))))) (DFunLike.coe (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run i))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
          (q131.run i))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run
          (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16
          (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run i))))))) × Z) e x).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run
          (q113.run (q125.run (q131.run i))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run i))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) → Fin (q74 (q113.run (q125.run
          (q131.run i)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run i)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run i))))) - OfNat.ofNat
          (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run i)))))))) (@Transfer.tr_std q131.stage (Type 1) Type) q388 :);
          have q394 : (∀ (q390 : ShelfModel.Sample), ∃ (Z : Type), Finite Z ∧ Nonempty Z ∧ ∃ (e : (Fin (q50 (q72.run (q113.run (q125.run (q131.run q390))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run q390))))))) → Bool) × Bool) ≃ (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run (q43.run
            (q72.run (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run (q125.run (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390))))))) × Z), ∀ (p : (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool) ≃ (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool)) (x : Fin
            (q50 (q72.run (q113.run (q125.run (q131.run q390))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool) × Bool), Eq (α := Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
            (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run (q125.run
            (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) ((DFunLike.coe (α := Fin (q50 (q72.run (q113.run (q125.run (q131.run q390))))) → (q2
            (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool) × Bool) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run q390))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run q390))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run (q125.run (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) × Z) e
            (DFunLike.coe (F := (Fin (q50 (q72.run (q113.run (q125.run (q131.run q390))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool) × Bool) ≃ (Fin (q50 (q72.run (q113.run (q125.run
            (q131.run q390))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool) × Bool)) (β := fun (x : Fin (q50 (q72.run (q113.run (q125.run (q131.run q390))))) → (q2 (q6.run (q11.run (q43.run
            (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool) × Bool) => Fin (q50 (q72.run (q113.run (q125.run (q131.run q390))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool) × Bool)
            (Equiv.arrowCongr (Equiv.refl (Fin (q50 (q72.run (q113.run (q125.run (q131.run q390))))))) (Equiv.prodCongr p (Equiv.refl Bool))) x : Fin (q50 (q72.run (q113.run (q125.run (q131.run q390))))) → (q2 (q6.run (q11.run (q43.run
            (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool) × Bool)).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
            (q131.run q390))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run (q125.run (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run
            (q72.run (q113.run (q125.run (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390))))))) (DFunLike.coe (F := (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run
            (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run (q125.run (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) ≃ (Fin
            (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run q390)))))) → Fin (q74 (q113.run (q125.run (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) × Fin (q16 (q43.run
            (q72.run (q113.run (q125.run (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))))) (β := fun (x : Fin (Nat.cast (nat_lit 2) * q45
            (q72.run (q113.run (q125.run (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run
            (q125.run (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) => Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
            (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run (q125.run
            (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run
            (q125.run (q131.run q390))))))) (Equiv.arrowCongr (Equiv.refl (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))))) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl (q8 (q11.run (q43.run (q72.run
            (q113.run (q125.run (q131.run q390)))))))) (Local.echo (n := q48 (q72.run (q113.run (q125.run (q131.run q390))))) (Function.Embedding.trans (β := Bool × Fin (q76 (q113.run (q125.run (q131.run q390))))) (Function.Embedding.trans
            (q126 (q131.run q390)) { toFun := fun (i : Fin (q76 (q113.run (q125.run (q131.run q390))))) => (false, i), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run
            (q131.run q390))))) }) { toFun := fun (x : Bool × Fin (q76 (q113.run (q125.run (q131.run q390))))) => (⟨OfNat.ofNat (nat_lit 0), pointPatch._proof_1 ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun
                                       (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run q390))))) (q74 (q113.run (q125.run (q131.run q390)))), q132 q390⟩⟩, x), inj' := pointPatch._proof_7 ⟨Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q76 (q113.run (q125.run (q131.run q390))))) (q74 (q113.run (q125.run (q131.run q390)))), q132 q390⟩ }) p)) (Equiv.refl (Fin (q14 (q43.run
            (q72.run (q113.run (q125.run (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390)))))))))) : (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run (q43.run (q72.run
            (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run (q125.run (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) ≃ (Fin
            (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run
            (q131.run q390)))))) → Fin (q74 (q113.run (q125.run (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) × Fin (q16 (q43.run
            (q72.run (q113.run (q125.run (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))))) (DFunLike.coe (β := fun (x : Fin (q50 (q72.run
            (q113.run (q125.run (q131.run q390))))) → (q2 (q6.run (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) → Bool) × Bool) => (Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
            (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run (q125.run
            (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390))))))) × Z) e x).1 : Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run
            (q131.run q390))))) → Fin (Nat.cast (nat_lit 2) * q45 (q72.run (q113.run (q125.run (q131.run q390))))) → (q8 (q11.run (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) → Fin (q74 (q113.run (q125.run
            (q131.run q390)))) × Bool × Fin (q76 (q113.run (q125.run (q131.run q390)))) → Bool) × Fin (q14 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))) × Fin (q16 (q43.run (q72.run (q113.run (q125.run
            (q131.run q390))))) - OfNat.ofNat (nat_lit 1) + OfNat.ofNat (nat_lit 1)) × Fin (q18 (q43.run (q72.run (q113.run (q125.run (q131.run q390)))))))) := (fun (q390 : ShelfModel.Sample) => let q391 := (q113.run (q125.run
          (q131.run q390)) :); let q392 := (q43.run (q72.run q391) :); (q0 (q7 (q11.run q392)) (q12 q392) _ _ _ _ (q44 (q72.run q391)) _ _ _ (q73 q391) _ _ (q114 (q125.run (q131.run q390))) (q126 (q131.run q390)) (q132 q390) :) :);
          (Transfer.doneBase q131.stage _ (Transfer.finish _ _ q389 q394) :) :); (Transfer.dischargeProof _ _ _ (id pointPatch._proof_3) _ q130 q396 :) :); (Transfer.discharge _ _ (Seats I) _ _ q124 q398 :) :);
          (Transfer.dischargeProof _ _ _ b _ q112 q399 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72.stage Type ℕ) q400 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72.stage Type ℕ) q402 :) :);
          (Transfer.dischargeProof _ _ _ w _ q71 q404 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43.stage Type ℕ) q405 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43.stage Type ℕ) q407 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43.stage Type ℕ) q409 :) :); (Transfer.dischargeProof _ _ _ a _ (Transfer.tr_eq _ _ (hcard Rain) _ _ _ q40 q42) q411 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q13 Type ℕ) q413 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q415 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℕ) q417 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q13 Type ℕ) q419 :) :); (Transfer.dischargeProof _ _ _ r _ q10 q421 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) Type) q422 :) :);
          (Transfer.dischargeProof _ _ _ i _ q5 q424 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q425 :)
        exact Transfer.doneClose _ _ q427); rename_i qc3 qc2 qc1 _; clear I R qc3 qc2 qc1 sample row small k w b Ω r i a; intro I i R r capture capture capture capture a capture capture capture w capture capture b k capture)
    apply Display.roll _ _ w b
    apply Display.array; apply Display.array
    exact ((display_echo _).array _).noise _ _ a
  exact sampler small e h
