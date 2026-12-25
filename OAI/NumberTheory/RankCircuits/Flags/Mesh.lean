-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Flags.Round

/-!
# Uniform meshes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.Grain
open Growth
set_option synthInstance.maxSize 4096

variable {G : Scale}

/-- Inclusive endpoints and widths in [d,e]. -/
structure HasMesh (s : Grain G) (a b d e : ℝˢ) : Prop where
  lo : s.lo = a
  hi : s.hi = b
  lower (i) : d ≤ s.width i
  fine : s.Fine e

theorem HasMesh.upper {s : Grain G} {a b d e} (h : s.HasMesh a b d e) (i) :
    s.width i ≤ e := h.fine.2 i

/-- n equal steps of signed width r. -/
def linePoints (a r : ℝˢ) (n : ℕˢ) : HFinset ℝˢ :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℕ) (fun ρ => Finset ℝ) (fun ρ => Finset.image (fun i => (delta% (delta% (delta% ρ.1).1).2) + Nat.cast i * (delta% (delta% ρ.1).2)) (Finset.range ((delta% ρ.2) + 1)))
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) r) n) (HFinset
    (fixed ℝ)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q14 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 a q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
         (fixed ℝ) _ a _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q12 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 r q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ q6 q8 q7 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q9 q3 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun ρ => Finset.image (fun i => ρ.1.1.2 + Nat.cast i * ρ.1.2) (Finset.range (ρ.2 + 1))) _
         (HFinset (fixed ℝ)) _ q10 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) :); (Transfer.doneBase q1 _ q11 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
       exact Transfer.doneClose _ _ q18))

theorem linePoints_mem {a r x n} :
    x ∈ linePoints a r n ↔ ∃ i : ℕˢ, i ≤ n ∧ a + (i : ℝˢ)*r = x := by
  (suffices q0 : ∀ {a r : ℝ} {n : ℕ} {x : ℝ}, x ∈ Finset.image (fun i => a + Nat.cast i * r) (Finset.range (n + 1)) ↔ ∃ i ≤ n, a + Nat.cast i * r = x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      have q29 := fun (q12 : ShelfModel.Stage) => have q27 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12 n q13) => have q25 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q12 a q15) => have q19 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ a _ q15 (@Transfer.Prog.models_empty q12) q16 :); have q23 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q12 r q17) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ q17 q19 q18 :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q13 q20 q14 :); have q22 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun ρ => Finset.image (fun i => ρ.1.1.2 + Nat.cast i * ρ.1.2) (Finset.range (ρ.2 + 1))) _
        (HFinset q4) _ q21 (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q12) (@Transfer.tr_std q12 Type ℝ))) :); (Transfer.doneBase q12 _ q22 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℝ) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℝ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type ℕ) q27 :)
      have q62 := fun (q1 : ShelfModel.Stage) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q60 := (fun
        (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q58 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 r q5) => have q56 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q29) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q7 (@Transfer.Prog.models_push q1 _ _ q4 _ r _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ a _ q2 (@Transfer.Prog.models_empty q1) q3) q6) q8) :);
        have q31 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (linePoints a r n) (fun i =>
        ⟨PUnit.unit, ℝ⟩) (fun i => Finset.image (fun i_1 => q2 i + Nat.cast i_1 * q5 i) (Finset.range (q7 i + 1))) q11 q30 :); have q54 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 x q9) => have q32 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) q4 _ x _ q9 q31 q10 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q32 :); have q49 := (fun (q34 : Obj.El (fixed ℕ)) (q35 : Reidx q1) (q36 : ShelfModel.Sample → ℕ)
        (q37 : Rep q35.stage q34 q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ q36 (@Transfer.Prog.models_empty q35.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _
        (fun i => q7 (q35.run i)) q38 (Rep.reidx q8 q35) :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q39 :); have q41 := (@instAddHy._proof_1 ℝ Real.instAdd a (hnatCast q34 * r) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q3 q35) :); have q43 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast q34) r :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q34) _ q38 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast q34) _ (fun i => Nat.cast (q36 i))
        (@Transfer.Prog.models_empty q35.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ (fun i => q5 (q35.run i)) q45 (Rep.reidx q6 q35) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
        (hnatCast q34 * r) _ (fun i => Nat.cast (q36 i) * q5 (q35.run i)) q42 (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q46) :); have q48 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q41 _ q47) (Rep.reidx q10 q35) :);
        (Transfer.tr_and _ _ _ _ q40 q48 :) :); have q50 := (Transfer.tr_ex _ _ (fun i => i ≤ n ∧ a + hnatCast i * r = x) (fun i i_1 => i_1 ≤ q7 i ∧ q2 i + Nat.cast i_1 * q5 i = q9 i) (@Transfer.tr_std q1 Type ℕ) q49 :); have q52 := (fun
        (q51 : ShelfModel.Sample) => @q0 (q2 q51) (q5 q51) (q7 q51) (q9 q51) :); have q53 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q33 q50) q52 :); (Transfer.doneBase q1 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q58 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q60 :)
      exact Transfer.doneClose _ _ q62); clear a r x n; intro a r n x); simp

set_option maxHeartbeats 4000000 in
theorem linePoints_card (a r : ℝˢ) (n : ℕˢ) :
    (HFinset.card (linePoints a r n) : ℝˢ) ≤ (n : ℝˢ)+1 := by
  (suffices q0 : ∀ (x4 : ℝ), ∀ (x5 : ℝ), ∀ (x6 : ℕ), @LE.le ℝ _ (Nat.cast (Finset.card (Finset.image (fun i => x4 + Nat.cast i * x5) (Finset.range (x6 + 1))))) (Nat.cast x6 + 1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q9 := HFinset.card (linePoints a r n)
      have q28 := fun (q11 : ShelfModel.Stage) => have q26 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q11 n q12) => have q24 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q11 a q14) => have q18 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ a _ q14 (@Transfer.Prog.models_empty q11) q15 :); have q22 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q11 r q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ r _ q16 q18 q17 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q12 q19 q13 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Finset ℝ) (fun ρ => Finset.image (fun i => ρ.1.1.2 + Nat.cast i * ρ.1.2) (Finset.range (ρ.2 + 1))) _
        (HFinset q4) _ q20 (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q11) (@Transfer.tr_std q11 Type ℝ))) :); (Transfer.doneBase q11 _ q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℝ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℝ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q26 :)
      have q35 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast n) 1
      have q51 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q49 := (fun
        (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q47 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 r q5) => have q45 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 n q7) => have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q28) _ (@Transfer.Prog.models_push q1 _ _ _ _ n _ q7 (@Transfer.Prog.models_push q1 _ _ q4 _ r _ q5 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ a _ q2 (@Transfer.Prog.models_empty q1) q3) q6) q8) :);
        have q30 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q4) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q4) (linePoints a r n) (fun i =>
        ⟨PUnit.unit, ℝ⟩) (fun i => Finset.image (fun i_1 => q2 i + Nat.cast i_1 * q5 i) (Finset.range (q7 i + 1))) q10 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q4 (linePoints a r n)) _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i => Finset.card (Finset.image (fun i_1 => q2 i + Nat.cast i_1 * q5 i) (Finset.range (q7 i + 1)))) (@Transfer.Prog.models_empty q1) q31 :);
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast q9) _ (fun i => Nat.cast (Finset.card (Finset.image (fun i_1 =>
        q2 i + Nat.cast i_1 * q5 i) (Finset.range (q7 i + 1))))) (@Transfer.Prog.models_empty q1) q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q7 (@Transfer.Prog.models_empty q1) q8 :);
        have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast n) _ (fun i => Nat.cast (q7 i))
        (@Transfer.Prog.models_empty q1) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 1 _ (fun i => 1) q38 (@Transfer.tr_std q1 ℝ 1) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (hnatCast n + 1) _
        (fun i => Nat.cast (q7 i) + 1) q34 (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q39) :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q40 :); have q43 := (fun (q42 : ShelfModel.Sample) => q0 (q2 q42) (q5 q42)
        (q7 q42) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q41 q43) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q49 :)
      exact Transfer.doneClose _ _ q51); clear a r n; intro a r n); exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range _))

def line (G : Scale) (a r : ℝˢ) (n : ℕˢ)
    (ma : G.Mod a) (mr : G.Mod r)
    (mn : G.Mod n) : Grain G where
  points := linePoints a r n
  nonempty := ⟨_,linePoints_mem.mpr ⟨n,le_rfl,rfl⟩⟩
  light := ⟨by (set_option backward.isDefEq.respectTransparency false in
                let q2 : (Hy ℝ) := hnatCast (HFinset.card (linePoints a r n))
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Tropic.Step.one q5
                have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                let q10 := Tropic.Step.two q5
                let q11 : (Hy ℝ) := hnatCast n + 1
                let q12 := Tropic.Op.sub q5 q2 q11
                let q13 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hnatCast n) (Tropic.fork q5 3 (fun h => q11) fun h => q12)) }
                have q14 := Tropic.spot_intro q5 q13 2 (hnatCast n) 11 rfl rfl
                have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q11)
                have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q11 11 rfl rfl) _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) (Tropic.Op.subRow q5 q2 q11)
                have q17 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
                have q23 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q2 q11) (linePoints_card a r n)
                have q24 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q13 4 q12 11 rfl rfl) q23
                have q34 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                have q36 := fun (q1 : ¬Scale.Mod G q2) => have q20 := (fun (q18 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q13 _ _ q6 _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q2 _
                  (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q8 _ (@Tropic.Mag.weak q5 q13 _ q10 q2 _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q18 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
                  (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q13 _ 11 rfl rfl)) :); have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _ q17
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q21 :); have q28 := (fun (q26 : Tropic.Good q5 true true q2) => have q27 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (HFinset.card (linePoints a r n))) q26 :);
                  (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1 q27 :) :); have q30 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (hnatCast n)) => have q25 := (Tropic.Lin.plus q5 q13 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q14 q9) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q24 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 11 1))
                  (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 0
                  (@Tropic.checked q5 q13 _ 11 rfl rfl) q28 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _
                  (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) mn q31 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) _ _ q14 (Classical.byContradiction q30)
                  (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q6 11 rfl rfl) _ _
                  (Tropic.spot_intro q5 q13 1 q2 11 rfl rfl) q1 q8 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33) q34 :); (Tropic.Mag.finish _ _ q35 :)
                exact Classical.byContradiction q36)⟩
  mod := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := linePoints_mem.mp hx
    have : (i : ℝˢ) ≤ n := by exact_mod_cast h
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast i
     let q3 := q2 * r
     let q4 := a + q3
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.one q7
     have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
     let q11 := Tropic.Op.sub q7 q2 (hnatCast n)
     let q12 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => q2) fun h => r)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q3) fun h =>
       hnatCast n) (Tropic.fork q7 6 (fun h => a) fun h => q11)) }
     have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q12 0 q8 15 rfl rfl)
     have q14 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q13)
     let q16 := Tropic.Step.two q7
     have q17 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 a _ (@Tropic.spot_intro q7 q12 6 a 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q12 4 q3 15 rfl rfl) q4 _
       (Tropic.spot_intro q7 q12 1 q4 15 rfl rfl) rfl))
     have q37 := Tropic.spot_intro q7 q12 5 (hnatCast n) 15 rfl rfl
     have q39 := @Iff.mp _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q2 (hnatCast n)) this
     have q40 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q7 q12 7 q11 15 rfl rfl) q39
     have q55 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))))) 15 rfl rfl
     have q57 := fun (q1 : ¬Scale.Mod G q4) => have q23 := (fun (q18 : Tropic.Cmp q7 q16 q4 a) => have q19 := (Tropic.Step.cmp_link _ _ _ _ q18 (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q12 6 a 15 rfl rfl) _ _ (Tropic.spot_intro q7 q12 0 q8 15 rfl rfl) ma q19 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 1 q4 15 rfl rfl) _ _
       (Tropic.spot_intro q7 q12 6 a 15 rfl rfl) q18 (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 q8 15 rfl rfl) _ _
       (Tropic.spot_intro q7 q12 1 q4 15 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q20 _ q21) (@Tropic.checked q7 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q22 :) :); have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q7 q12 6 a 15 rfl rfl) q23 :); have q28 := (fun (q15 : ¬Tropic.Cmp q7 q16 q4 q3) => have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q12 4 q3 15 rfl rfl) q15 :);
       have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q24 (Tropic.Pack.spot (Nat.pow 15 4)) q25 :); (Tropic.Lin.finish q7 q12 false q4 false (Tropic.Pack.spot (Nat.pow 15 1))
       (Tropic.spot_intro q7 q12 1 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q26) 0 (@Tropic.checked q7 q12 _ 15 rfl rfl) (Tropic.Step.cmp_z q7
       (Scale.v G) q4 q8 q1) :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) :); have q30 := (Tropic.Mag.ofMul _ _ _ _
       (Tropic.spot_intro q7 q12 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q7 q12 3 r 15 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q3 15 rfl rfl) rfl q29 :); have q33 := (fun (q31 : Tropic.Good q7 false false r) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q28) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) (Tropic.Step.prod_right q7 q2 r q3 rfl q31) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q12 3 r 15 rfl rfl) _ _
       (Tropic.spot_intro q7 q12 0 q8 15 rfl rfl) mr q33 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q35 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q30 :); have q36 := (Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.plus _ _ _ _ q35 _ q34) :);
       have q46 := (fun (q43 : Tropic.Good q7 true true q2) => have q44 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast i) q43 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1)
       (Tropic.Step.prod_left q7 q2 r q3 rfl q44) :) :); have q48 := (fun (q38 : ¬Tropic.Cmp q7 q16 q2 (hnatCast n)) => have q41 := (Tropic.Lin.plus q7 q12 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
       (Tropic.Lin.ofSmall _ _ true _ true _ _ q37 q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q2 _ (@Tropic.Lin.radd q7 q12 q11 _
       (@Tropic.spot_intro q7 q12 7 q11 15 rfl rfl) _ _ q37 q2 _ (Tropic.spot_intro q7 q12 2 q2 15 rfl rfl) (@Tropic.Op.subRow q7 q2 _))) _ q41 :); (Tropic.Lin.finish q7 q12 true q2 true (Tropic.Pack.spot (Nat.pow 15 2))
       (Tropic.spot_intro q7 q12 2 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) q42 0 (@Tropic.checked q7 q12 _ 15 rfl rfl) q46 :) :); have q51 := (fun
       (q49 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) (Tropic.Step.prod_left q7 q2 r q3 rfl q49) :);
       have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q7 q12 0 q8 15 rfl rfl) mn q52 (Tropic.Mag.rootMark q7 (Scale.v G)) :);
       have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.plus q7 q12 _ _ (@Tropic.Mag.weak q7 q12 _ q16 q4 _ (Tropic.spot_intro q7 q12 1 q4 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q12 4 q3 15 rfl rfl) (Classical.byContradiction q28)
       (Tropic.Step.cmp_z q7 (Scale.v G) q4 q8 q1) (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q12 _ q16 q2 _ (Tropic.spot_intro q7 q12 2 q2 15 rfl rfl) _ _ q37 (Classical.byContradiction q48) q51 (Tropic.Mag.twoMark q7
       (Scale.v G)))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q12 0 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q4 15 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q36 _ q54) q55 :);
       (Tropic.Mag.finish _ _ q56 :)
     exact Classical.byContradiction q57)

set_option maxHeartbeats 20000000 in
theorem legal_line : Legal (@line G) := by unfold line; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                             fun J_5 r_4 x_5 a_5 => (Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_5) (Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) × ℕ) (fun ρ => Finset ℝ) (fun ρ => Finset.image
                                                                       (fun i => ρ.1.1.2 + ↑i * ρ.1.2) (Finset.range (ρ.2 + 1))) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℕ) (Transfer.Prog.plot_push
                                                                       ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app
                                                                       (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                                       (legal_ieval_const r_4 J_5) (plot_id J_5) :) :) :) :) :) :)) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5)
                                                                       (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5) :) :) :) :) :)) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app
                                                                       (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5) :) :) :) :))) :) (plot_proof fun i =>
                                                                       line._proof_3 G (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (x_2 (ieval r_2 (ieval r_3
                                                                       (ieval r_4 i)))) (x_5 i)) :) (plot_proof fun i => line._proof_4 (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3
                                                                       (ieval r_4 i))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))))) :) (plot_proof fun i => @line._proof_2 G (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))
  (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (x_3 (ieval r_3 (ieval r_4 i))) (x_4 (ieval r_4 i)) (x_5 i)) :)

variable {s : Grain G} {a r : ℝˢ} {n : ℕˢ}

theorem line_mem {ma mr mn x} :
    x ∈ line G a r n ma mr mn ↔ ∃ i : ℕˢ, i ≤ n ∧ a + (i : ℝˢ)*r = x :=
  linePoints_mem

theorem line_card {ma mr mn} :
    ((line G a r n ma mr mn).card : ℝˢ) ≤ (n : ℝˢ)+1 := by
  rw [card,index,HFinset.hcard_sub]; exact linePoints_card ..

set_option maxHeartbeats 4000000 in
theorem line_mesh {ma mr mn} (hr : 0 ≤ r) :
    (line G a r n ma mr mn).HasMesh a (a + (n : ℝˢ) * r) r r := by
  set s := line G a r n ma mr mn
  (suffices q0 : (∀ (c : Obj.El (cell s)), width s c = r) → HasMesh s a (a + hnatCast n * r) r r from (by
      set_option backward.isDefEq.respectTransparency false in
      have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      have q12 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r
      have q13 := @Cash.Proof.normZero (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
      have q14 := @Cash.Proof.azl (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.z (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))
      have q15 := @Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q13 q14
      have q16 := @Cash.Proof.azr (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))
      have q17 := @Cash.Proof.normSub _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q12 q15 q16
      have q23 := @AddLeftCancelSemigroup.toIsLeftCancelAdd (Hy ℝ) AddCommGroup.toAddCancelCommMonoid.toAddLeftCancelMonoid.toAddLeftCancelSemigroup
      have q24 := @instIsOrderedAddMonoidHy _ _ _ Real.instIsOrderedAddMonoid
      have q25 := @contravariant_lt_of_covariant_le _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q24)
      have q26 := @IsLeftCancelAdd.addLeftReflectLE_of_addLeftReflectLT _ _ q23 _ q25
      have q27 := @instIsRightCancelAddOfAddRightReflectLE _ _ _ (@addRightReflectLE_of_addLeftReflectLE _ _ _ q26)
      have q28 := @covariant_swap_add_of_covariant_add _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q24)
      have q29 := @IsRightCancelAdd.addRightStrictMono_of_addRightMono _ _ q27 _ q28
      have q32 := @AddGroup.addLeftReflectLE_of_addLeftMono _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q24)
      have q33 := @IsLeftCancelAdd.addLeftStrictMono_of_addLeftMono _ _ (@instIsLeftCancelAddOfAddLeftReflectLE _ _ _ q32) _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q24)
      have q34 := @contravariant_lt_of_covariant_le _ _ _ (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q24)
      have q44 := Tropic.Op.ltNot ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }) (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }) r
      have q57 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q61 := @Cash.Proof.normOne (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
      have q72 := @Nat.cast_one (Obj.El (fixed ℕ)) instAddMonoidWithOneHy
      have q107 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
      have q108 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
      have q123 := @Cash.Proof.epsR (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))
      have q124 := @Cash.Proof.mLeaf _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q123 rfl
      have q154 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q155 := @Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q12 q154
      have q163 := @Cash.Proof.normAtom (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a
      have q171 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
      have q177 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))
      have q178 := @Cash.Proof.mLeaf _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q177 rfl
      have q212 := @Cash.Proof.epsR (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))
      have q213 := @Cash.Proof.mLeaf _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q212 rfl
      have q245 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q252 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
      have q307 := fun (q1 : Obj.El (cell s)) => have q137 := (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) :); have q138 := (@Cash.Proof.normAtom (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) :); have q139 := (@Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :);
        have q140 := (@Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q138 q139 :); have q141 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
        (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q142 := (@Cash.Proof.normSub _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q137 q140 q141 :); have q143 := (@Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q144 := (@Cash.Proof.cLeaf
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q145 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q143 q144 q14 :);
        have q146 := (@Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q142 q145 :); have q147 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
        (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q148 := (@Cash.Proof.aj (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q149 := (@Cash.Proof.right0 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q147 q148 :); have q150 := (@Cash.Proof.normSub _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q12 q146 q149 :); have q152 := (fun (q136 : Cash.Proof.cmp Cash.Proof.Kind.gt (right s q1 - left s q1) r) => @Cash.Proof.certify _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ q150 q136 :); have q156 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q157 := (@Cash.Proof.aj (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q158 := (@Cash.Proof.left0 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q156 q157 :); have q159 := (@Cash.Proof.normSub _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q142 q155 q158 :); have q161 := (fun (q153 : Cash.Proof.cmp Cash.Proof.Kind.gt r (right s q1 - left s q1)) => @Cash.Proof.certify _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ q159 q153 :); have q185 := (@Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q137 q144 :); have q186 := (@Cash.Proof.ajs (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q205 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q214 := (@Cash.Proof.epsR (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) :); have q215 := (@Cash.Proof.mLeaf _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q214 rfl :);
        have q216 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q217 := (@Cash.Proof.mulL _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ q213 q215 q216 :); have q237 := (@Cash.Proof.both _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q171 q143 q14 :); have q243 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q246 := (@Cash.Proof.azr (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q247 := (@Cash.Proof.right1 _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q245 q246 :); have q248 := (@Cash.Proof.azl (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q253 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q252 q143 q14 :); have q254 := (@Cash.Proof.both _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q253 q144 q14 :); have q266 := (@Cash.Proof.left1 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q139 q16 :); have q267 := (@Cash.Proof.aj
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q280 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q286 := (@Cash.Proof.cLeaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q287 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q286 q171 q14 :); have q305 := (fun
        (q2 : Obj.El (fixed ℕ)) (q3 : q2 ≤ n ∧ a + hnatCast q2 * r = left s q1) => have q58 := (@Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q59 := (@Cash.Proof.both _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q57 q58 q14 :); have q60 := (@Cash.Proof.normAtom (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) :);
        have q62 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) :); have q63 := (@Cash.Proof.normAdd _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q60 q61 q62 :); have q64 := (@Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q63 q59 :); have q69 := (@congrArg _ (Hy ℝ) _ _
        (HAdd.hAdd (hnatCast q2)) (@hnatCast_one ℝ Real.semiring) :); have q70 := (Eq.trans (@hnatCast_add ℝ Real.semiring q2 1) q69 :); have q73 := (@congrArg _ (Obj.El (fixed ℕ)) _ _ (HAdd.hAdd q2) (Eq.symm q72) :);
        have q74 := (@congrArg _ (Obj.El (fixed ℕ) → Prop) _ _ LE.le q73 :); have q75 := (@congrArg _ (Obj.El (fixed ℕ)) _ _ (HAdd.hAdd q2) q72 :); have q76 := (@congrArg _ (Obj.El (fixed ℕ) → Prop) _ _ LE.le q75 :);
        have q77 := (@congrArg _ (Hy ℝ → Prop) _ _ LE.le (@congrArg _ (Hy ℝ) _ _ hnatCast q73) :); have q130 := (@Cash.Proof.epsL (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) :); have q131 := (@Cash.Proof.preL _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r _ _ _ 1 q130 :); have q132 := (@Cash.Proof.mLeaf _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q131 rfl :);
        have q164 := (@Cash.Proof.epsR (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) :); have q165 := (@Cash.Proof.preR _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r _ _ _ 1 q164 :); have q166 := (@Cash.Proof.mLeaf _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl :); have q167 := (@Cash.Proof.normMul _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q60 q12 q166 :);
        have q168 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q169 := (@Cash.Proof.normAdd _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q163 q167 q168 :); have q170 := (@Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q172 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q170 q171 q14 :);
        have q173 := (@Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q169 q172 :); have q174 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
        (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q175 := (@Cash.Proof.normSub _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q138 q173 q174 :); have q179 := (@Cash.Proof.aj (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q180 := (@Cash.Proof.mulL _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ q178 q166 q179 :); have q181 := (@Cash.Proof.normMul _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q63 q12 q180 :);
        have q182 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.node (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q183 := (@Cash.Proof.right1 _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q168 q182 :); have q184 := (@Cash.Proof.normAdd _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q163 q181 q183 :); have q187 := (@Cash.Proof.aj
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q188 := (@Cash.Proof.left1 _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q186 q187 :); have q189 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.node (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))))) :); have q190 := (@Cash.Proof.left1 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q188 q189 :); have q191 := (@Cash.Proof.normSub _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q184 q185 q190 :); have q192 := (@congrArg _ (Obj.El (fixed ℝ) → Hy ℝ) _ _ HMul.hMul q70 :); have q193 := (@congrArg _ (Obj.El (fixed ℝ)) _ _ (HAdd.hAdd a)
        (congrFun' q192 r) :); have q197 := (@Cash.Proof.preL _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) _ _ _ 1 q177 :); have q198 := (@Cash.Proof.mLeaf _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q197 rfl :); have q199 := (@Cash.Proof.normMul _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q60 q12 q198 :);
        have q200 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q201 := (@Cash.Proof.normAdd _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q163 q199 q200 :); have q202 := (@Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q203 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q202 q171 q14 :);
        have q204 := (@Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q201 q203 :); have q206 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
        (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.node (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q207 := (@Cash.Proof.right1 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q205 q206 :); have q208 := (@Cash.Proof.normSub _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q138 q204 q207 :); have q210 := (@Cash.Proof.epsR (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q211 := (@Cash.Proof.mLeaf _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q210 rfl :);
        have q218 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q219 := (@Cash.Proof.mulL _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ q211 q217 q218 :); have q221 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q222 := (@Cash.Proof.mulL _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ q178 q198 q221 :); have q223 := (@Cash.Proof.normMul _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q63 q12 q222 :); have q224 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))))) :); have q225 := (@Cash.Proof.normAdd _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q163 q223 q224 :); have q226 := (@Cash.Proof.both _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q154 q202 q14 :); have q227 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q226 q171 q14 :);
        have q228 := (@Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q225 q227 :); have q229 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
        (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))))) (@Cash.Proof.node (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q230 := (@Cash.Proof.right1 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q205 q229 :); have q231 := (@Cash.Proof.normSub _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q138 q228 q230 :); have q233 := (@Cash.Proof.azl (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q234 := (@Cash.Proof.right0 _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q154 q233 :); have q235 := (@Cash.Proof.right0 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q234 q206 :); have q238 := (@Cash.Proof.both _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q202 q237 q14 :); have q244 := (@Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q249 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q244 q247 q248 :);
        have q250 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q243 q249 q148 :); have q259 := (@Cash.Proof.epsR (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
        (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q260 := (@Cash.Proof.mLeaf _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q259 rfl :);
        have q261 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q262 := (@Cash.Proof.mulL _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ q260 q213 q261 :); have q263 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q264 := (@Cash.Proof.mulL _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ q215 q262 q263 :); have q268 := (@Cash.Proof.right1 _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q267 q187 :); have q269 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q266 q268 q189 :);
        have q288 := (@Cash.Proof.azr (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q289 := (@Cash.Proof.left1 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q287 q288 :); have q303 := (fun (q4 : q2 ≤ n)
        (q5 : a + hnatCast q2 * r = left s q1) => have q176 := (@Cash.Proof.certify _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.eq _ _ _ q175 q5 :); have q209 := (@Cash.Proof.certify _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.eq _ _ _ q208 q5 :); have q220 := (@Cash.Proof.heqMul _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q209 q219 :);
        have q265 := (@Cash.Proof.heqMul _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q176 q264 :); have q301 := (fun (q6 : Obj.El (fixed ℕ)) (q7 : q6 ≤ n ∧ a + hnatCast q6 * r = right s q1) =>
        have q19 := (Tropic.Op.ltNot ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }) (hnatCast q2) (hnatCast q6) :); have q21 := (Tropic.Op.ltNot
        ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }) (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }) ((hnatCast q6 - hnatCast q2) * r) :);
        have q22 := (@sub_mul (Hy ℝ) CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocRing (hnatCast q6) (hnatCast q2) r :); have q30 := (@sub_pos _ _ _ q29 (hnatCast q6 * r) (hnatCast q2 * r) :);
        have q31 := (@congrArg _ Prop _ _ (fun _a => _a) (propext q30) :); have q35 := (@add_lt_add_iff_left _ _ _ q33 q34 a (hnatCast q2 * r) (hnatCast q6 * r) :); have q38 := (@Eq.refl (Hy ℝ) ((hnatCast q6 - hnatCast q2) * r) :);
        have q39 := (Tropic.Op.leSub ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }) (hnatCast q6) (hnatCast q2) :); have q56 := (@Cash.Proof.normAtom (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) :); have q65 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) :); have q66 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.node (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) :); have q67 := (@Cash.Proof.right0 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q65 q66 :); have q68 := (@Cash.Proof.normSub _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q56 q64 q67 :); have q71 := (congrFun' (@congrArg _ (Hy ℝ → Prop) _ _ LE.le q70) (hnatCast q6) :); have q78 := (@hnatCast_le _ _ _ Real.instIsStrictOrderedRing
        (q2 + Nat.cast 1) q6 :); have q79 := (Eq.trans (congrFun' q77 (hnatCast q6)) (propext q78) :); have q80 := (Eq.trans (Eq.trans (congrFun' q74 q6) (congrFun' q76 q6)) (Eq.symm (Eq.trans q79 (congrFun' q76 q6))) :);
        have q125 := (@Cash.Proof.epsL (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) :); have q126 := (@Cash.Proof.preL _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r _ _ _ 1 q125 :); have q127 := (@Cash.Proof.mLeaf _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 rfl :); have q128 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
        (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q129 := (@Cash.Proof.mulR _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ q124 q127 q128 :); have q133 := (@Cash.Proof.aj (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q134 := (@Cash.Proof.mulR _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ q129 q132 q133 :); have q271 := (@Cash.Proof.epsR (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))) :); have q272 := (@Cash.Proof.preR _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r _ _ _ 1 q271 :); have q273 := (@Cash.Proof.mLeaf _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q272 rfl :); have q274 := (@Cash.Proof.normMul _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q56 q12 q273 :);
        have q275 := (@Cash.Proof.ajs (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre
        (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q276 := (@Cash.Proof.normAdd _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q163 q274 q275 :); have q277 := (@Cash.Proof.cLeaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q278 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q277 q171 q14 :);
        have q279 := (@Cash.Proof.normNeg _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ q276 q278 :); have q281 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })
        (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El
        (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.node (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) a 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q282 := (@Cash.Proof.right1 _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q280 q281 :); have q283 := (@Cash.Proof.normSub _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q137 q279 q282 :); have q285 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q290 := (@Cash.Proof.aj (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.node (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q6) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (hnatCast q2) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) :); have q291 := (@Cash.Proof.both _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q285 q289 q290 :); have q293 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q252 q277 q14 :);
        have q294 := (@Cash.Proof.both _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ _ _ q293 q244 q14 :); have q299 := (fun (q8 : q6 ≤ n) (q9 : a + hnatCast q6 * r = right s q1) => have q36 := (LT.lt.trans_eq
        (Eq.trans_lt q5 (@left_lt_right G s q1)) (Eq.symm q9) :); have q37 := (Eq.mpr (id (@congrArg _ Prop _ _ (fun _a => 0 < _a) q22)) (Eq.mpr (id q31) (Eq.mp (propext q35) q36)) :); have q43 := (fun
        (q20 : Tropic.Op.le { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } (hnatCast q6) (hnatCast q2)) => have q40 := (@Iff.mp _
        (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } true true (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } (hnatCast q6)
        (hnatCast q2))) q39 q20 :); have q41 := (Tropic.Step.prod_sign ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 })
        (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } (hnatCast q6) (hnatCast q2)) r ((hnatCast q6 - hnatCast q2) * r) q38 true false q40 hr :); (@Iff.mp (0 < (hnatCast q6 - hnatCast q2) * r)
        (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } true true ((hnatCast q6 - hnatCast q2) * r)) q21 q37 q41 :) :); have q49 := (fun
        (q46 : ¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } true false (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } (hnatCast q6)
        (hnatCast q2))) => have q47 := (Tropic.Step.prod_sign ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 })
        (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } (hnatCast q6) (hnatCast q2)) r ((hnatCast q6 - hnatCast q2) * r) rfl true false (Tropic.Step.sign_cover _ _ q46) hr :); (@Iff.mp
        (0 < (hnatCast q6 - hnatCast q2) * r) (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } true true ((hnatCast q6 - hnatCast q2) * r)) q21 q37 q47 :) :); have q52 := (fun
        (q45 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } true true r) => have q50 := (Tropic.Step.prod_sign ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 })
        (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } (hnatCast q6) (hnatCast q2)) r ((hnatCast q6 - hnatCast q2) * r) rfl false true (Classical.byContradiction q49) q45 :); (@Iff.mp
        (0 < (hnatCast q6 - hnatCast q2) * r) (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } true true ((hnatCast q6 - hnatCast q2) * r)) q21 q37 q50 :) :); have q53 := (@Iff.mpr (0 < r)
        (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 } true true r) q44 q52 :); have q54 := (fun (q18 : ¬(LT.lt (α := Hy ℝ) (hnatCast q2) (hnatCast q6) ∧ OfNat.ofNat (nat_lit 0) < r)) => q18
        (And.intro (Iff.mpr q19 q43) q53) :); have q55 := (@Cash.Proof.certify _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.gt _ _ _ q17 (And.right (Classical.byContradiction q54)) :); have q120 := (fun
        (q81 : ShelfModel.Stage) => have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q81) (@Transfer.tr_std q81 ℝ 0) :); have q118 := (fun (q82 : ShelfModel.Sample → ℕ)
        (q83 : Rep q81 q2 q82) => have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q2 _ q82 (@Transfer.Prog.models_empty q81) q83 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q2) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q2) _ (fun i => Nat.cast (q82 i)) (@Transfer.Prog.models_empty q81) q89 :); have q116 := (fun
        (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q81 q6 q84) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ q84 (@Transfer.Prog.models_empty q81) q85 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q6) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q6) _ (fun i => Nat.cast (q84 i)) q90 q92 :); have q94 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q93 :); have q114 := (fun (q86 : ShelfModel.Sample → ℝ) (q87 : Rep q81 r q86) => have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ r _ q86 q95 q87 :); have q97 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 < ρ.2) _ _ q96 :); have q112 := (fun (q98 : Reidx q81) (q99 : ∀ (i : ShelfModel.Sample), LT.lt (α := ℝ) (Nat.cast (q82 (q98.run i))) (Nat.cast (q84 (q98.run i))) ∧ OfNat.ofNat (nat_lit 0) < q86 (q98.run i)) =>
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q2 _ (fun i => q82 (q98.run i)) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx q83 q98) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ 1 _ (fun i => 1) q100 (@Transfer.tr_std q98.stage ℕ 1) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q2 1) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (q2 + 1) _ (fun i => q82 (q98.run i) + 1) (@Transfer.Prog.models_empty q98.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q6 _ (fun i => q84 (q98.run i)) q103 (Rep.reidx q85 q98) :);
        have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q104 :); have q110 := (fun (q106 : ShelfModel.Sample) => have q109 := (@Nat.cast_lt _ _ _ q107 Real.instZeroLEOneClass q108 (q82 (q98.run q106)) (q84
        (q98.run q106)) :); (cast (propext q109) (And.left (q99 q106)) :) :); (Transfer.doneBase q98.stage _ (Transfer.finish _ _ q105 q110) :) :); (Transfer.dischargeProof _ _ _ (Classical.byContradiction q54) _
        (Transfer.tr_and _ _ _ _ q94 q97) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℝ) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q116 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q118 :) :); have q121 := (Eq.mp q71 (cast q80 (Transfer.doneClose _ _ q120)) :); have q122 := (@Cash.Proof.certify _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.ge _ _ _ q68 q121 :); have q135 := (@Cash.Proof.hmul _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q55 q122 q134 :);
        have q194 := (Iff.mpr (@line_mem G a r n ma mr mn _) (@Exists.intro _ _ _ (@And.intro _ _ (@LE.le.trans _ _ _ q6 n (Transfer.doneClose _ _ q120) q8) (@rfl _ _))) :); have q195 := (Eq.mp (@congrArg _ Prop _ _
        (Membership.mem s) q193) q194 :); have q241 := (fun (q196 : ¬left s q1 < a + (hnatCast q2 + 1) * r) => have q232 := (@Cash.Proof.certify _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.ge _ _ _ q231
        (@Cash.Proof.negLT _ _ _ _ q196) :); have q236 := (@Cash.Proof.hadd _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q55 q232 q235 :); have q239 := (@Cash.Proof.hadd _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ Cash.Proof.Kind.gt _ _ _ q220 q236 q238 :); (@Cash.Proof.hfalse _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) q239 :) :); have q242 := (@Cash.Proof.certify _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.ge _ _ _ q191 (right_le q195 (Classical.byContradiction q241)) :); have q251 := (@Cash.Proof.hadd _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q176 q242 q250 :); have q257 := (fun (q162 : @Cash.Proof.Holds (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.gt
        (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.node (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) r 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (left s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) (right s q1) 1 (@Cash.Proof.eps (Obj.El (fixed ℝ))
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 })))))) => have q255 := (@Cash.Proof.hadd _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ Cash.Proof.Kind.ge _ _ _ q162 q251 q254 :); (@Cash.Proof.hfalse _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) q255 :) :); have q284 := (@Cash.Proof.certify _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.eq _ _ _ q283 q9 :); have q297 := (fun
        (q10 : ¬right s q1 - left s q1 = r) => have q258 := (Or.resolve_right (Or.imp q152 q161 (Cash.Proof.neCases _ _ _ q10)) q257 :); have q270 := (@Cash.Proof.hadd _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) _ _ _ _ _ q258 q265 q269 :); have q292 := (@Cash.Proof.hadd _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.gt _ _ _ _ q270 q284 q291 :);
        have q295 := (@Cash.Proof.hadd _ ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q135 q292 q294 :); (@Cash.Proof.hfalse _
        ({ f := instFieldHy, o := instLinearOrderHy, h := q11 }) q295 :) :); (@id (width s q1 = r) (Classical.byContradiction q297) :) :); (@And.casesOn _ _ (fun x => width s q1 = r) q7 q299 :) :); (@Exists.casesOn _ _ (fun x =>
        width s q1 = r) (@Iff.mp _ _ (@line_mem G a r n ma mr mn _) (@right_mem G s q1)) q301 :) :); (@And.casesOn _ _ (fun x => width s q1 = r) q3 q303 :) :);
        (@Exists.casesOn _ _ (fun x => width s q1 = r) (@Iff.mp _ _ (@line_mem G a r n ma mr mn _) (@left_mem G s q1)) q305 :)
      exact q0 q307); intro hw)
  refine ⟨?_,?_,fun c => (hw c).ge,hr,fun c => (hw c).le⟩
  · refine le_antisymm (lo_le (line_mem.mpr ⟨0,by (suffices q0 : ∀ {n : ℕ}, 0 ≤ n from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                        (@Transfer.tr_std q1 ℕ 0) :); have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :);
                                                        have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => @q0 (q2 q7)) :);
                                                        (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                                      exact Transfer.doneClose _ _ q11); clear n line_mesh mn s hw; intro n); simp, by simp⟩)) ?_
    obtain ⟨i,_,ei⟩ := line_mem.mp s.lo_mem
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Op.sub q3 a (lo s)
     have q5 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => lo s) fun h => a)) (Tropic.fork q3 3 (fun h => hnatCast i * r) (Tropic.fork q3 4 (fun h =>
       a + hnatCast i * r) fun h => Tropic.Op.sub q3 (a + hnatCast i * r) (lo s))) }) 2 a 13 rfl rfl
     have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => lo s) fun h => a)) (Tropic.fork q3 3 (fun h => hnatCast i * r) (Tropic.fork q3 4 (fun h =>
       a + hnatCast i * r) fun h => Tropic.Op.sub q3 (a + hnatCast i * r) (lo s))) }) 3 (hnatCast i * r) 13 rfl rfl
     have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => lo s) fun h => a)) (Tropic.fork q3 3 (fun h => hnatCast i * r) (Tropic.fork q3 4 (fun h =>
       a + hnatCast i * r) fun h => Tropic.Op.sub q3 (a + hnatCast i * r) (lo s))) }) 4 (a + hnatCast i * r) 13 rfl rfl
     have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (@Eq.refl (Obj.El (fixed ℝ)) (a + hnatCast i * r))
     have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 1 _ 13 rfl rfl) _ _ q7 (Tropic.Op.subRow q3 (a + hnatCast i * r) (lo s))
     have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
     have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 0 q4 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 1 _ 13 rfl rfl) a _ q5 (@Tropic.Op.subRow q3 a _))
     have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q10)
     have q13 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => lo s) fun h => a)) (Tropic.fork q3 3 (fun h => hnatCast i * r) (Tropic.fork q3 4 (fun h =>
       a + hnatCast i * r) fun h => Tropic.Op.sub q3 (a + hnatCast i * r) (lo s))) }) 5 (Tropic.Op.sub q3 (a + hnatCast i * r) (lo s)) 13 rfl rfl
     have q14 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) ei)
     have q15 := Tropic.Step.prod_sign q3 (hnatCast i) r (hnatCast i * r) rfl false false (trop_hnatCast i) hr
     have q16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Lin.ofGood _ _ _ q4 false _ _ q6 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q14)
     have q20 := fun (q1 : ¬a ≤ lo s) => have q18 := (fun (q17 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 a _) q17) :);
       (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => lo s) fun h => a)) (Tropic.fork q3 3 (fun h => hnatCast i * r) (Tropic.fork q3 4 (fun h => a + hnatCast i * r)
          fun h => Tropic.Op.sub q3 (a + hnatCast i * r) (lo s))) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q16) 0
          (@Tropic.checked q3 _ _ 13 rfl rfl) q18 :)
     exact Classical.byContradiction q20)
  · refine le_antisymm ?_ (le_hi (line_mem.mpr ⟨n,le_rfl,rfl⟩))
    obtain ⟨i,u,ei⟩ := line_mem.mp s.hi_mem
    have v : (i : ℝˢ) ≤ n := by exact_mod_cast u
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := fixed ℝ
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
     let q5 : (Obj.El q2) := Cash.Proof.pre (hnatCast i) 1 Cash.Proof.eps
     have q6 := @Cash.Proof.cLeaf (Obj.El q2) q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (hnatCast i)) q6
     have q8 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hnatCast n) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
     have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (hnatCast n)) q7 q8
     have q10 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ q9 v
     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q4) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
     have q12 := @Cash.Proof.azr (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre r 1 Cash.Proof.eps))
     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 r) q11 q12
     have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 hr
     have q15 := @Cash.Proof.epsL (Obj.El q2) q4 (Cash.Proof.pre r 1 Cash.Proof.eps)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (hnatCast n) _ _ _ 1 q15) rfl
     have q17 := Cash.Proof.preR r _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q4 q5)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
     have q19 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.aj _ _ _ _)
     have q20 := @Cash.Proof.normAtom (Obj.El q2) q4 (hi (line G a r n ma mr mn))
     have q21 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 a) (@Cash.Proof.normMul _ _ _ r _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (hnatCast n)) (@Cash.Proof.normAtom (Obj.El q2) q4 r) q16)
       (@Cash.Proof.ajs _ _ _ _)
     have q22 := @Cash.Proof.cLeaf (Obj.El q2) q4 (Cash.Proof.pre (hnatCast n) 1 (Cash.Proof.pre r 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q23 := Cash.Proof.pre a 1 Cash.Proof.eps
     have q24 := @Cash.Proof.cLeaf (Obj.El q2) q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := Cash.Proof.both _ _ _ _ _ _ _ q22 q24 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
     let q26 := Cash.Proof.pre (hi (line G a r n ma mr mn)) 1 Cash.Proof.eps
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     have q28 := @Cash.Proof.ajs (Obj.El q2) q4 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
     let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hnatCast n) 1 (Cash.Proof.pre r 1 Cash.Proof.eps))
     have q30 := @Cash.Proof.aj (Obj.El q2) q4 q29 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q27)
     have q31 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q21 q25) (Cash.Proof.right1 _ _ _ _ _ q28 q30)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
     have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 (hnatCast i)) (@Cash.Proof.normAtom (Obj.El q2) q4 r) q33
     let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     let q36 := Cash.Proof.pre r 1 q5
     let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     have q38 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q4 a) q34 (@Cash.Proof.ajs (Obj.El q2) q4 q35 q37)
     have q39 := @Cash.Proof.cLeaf (Obj.El q2) q4 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q40 := Cash.Proof.both _ _ _ _ _ _ _ q39 q24 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
     have q41 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q38 q40) (@Cash.Proof.right1 _ _ _ _ q27 _ _ q28 (@Cash.Proof.aj _ _ _ _))
     have q42 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q41 ei
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q36) rfl
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q23) rfl
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q26) (@Eq.refl Bool true)
     let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     have q47 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj (Obj.El q2) q4 q35 q46)
     have q48 := @Cash.Proof.aj (Obj.El q2) q4 q37 (Cash.Proof.node q35 q46)
     have q49 := Cash.Proof.heqMul _ _ _ q42 (Cash.Proof.mulL _ _ _ _ _ _ q43 q47 q48)
     have q50 := @Cash.Proof.cLeaf (Obj.El q2) q4 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q51 := @Cash.Proof.cLeaf (Obj.El q2) q4 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q27 q35 q46 Cash.Proof.z Cash.Proof.z Cash.Proof.z q50 q51 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
     have q53 := @Cash.Proof.right1 (Obj.El q2) _ q37 (Cash.Proof.node q35 q46) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q27) Cash.Proof.z q37 q52 (@Cash.Proof.azr (Obj.El q2) q4 q37)
     have q54 := Cash.Proof.left1 _ _ _ _ _ q53 (@Cash.Proof.aj (Obj.El q2) q4 q29 q37)
     have q56 := fun (q1 : ¬hi s ≤ a + hnatCast n * r) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (Cash.Proof.negLE _ _ _ q1) :); have q55 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
       (Cash.Proof.hmul _ _ _ _ _ q10 q14 q19) (Cash.Proof.hadd _ _ _ _ _ q32 q49 q54) (@Cash.Proof.both _ _ _ _ q29 q37 _ _ _ q22 (@Cash.Proof.cLeaf _ _ q36 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q55 :)
     exact Classical.byContradiction q56)

/-- n equal intervals between a and b (or just {a} when n=0). -/
def uniform (G : Scale) (a b : ℝˢ) (n : ℕˢ)
    (ma : G.Mod a) (mb : G.Mod b)
    (mn : G.Mod n) :=
  line G a ((b-a)/n) n ma (by
    have : (n : ℝˢ) = 0 ∨ 1 ≤ (n : ℝˢ) := by (suffices q0 : ∀ (x13 : ℕ), @Or (@Eq ℝ (Nat.cast x13) 0) (@LE.le ℝ _ 1 (Nat.cast x13)) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q14 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :);
                                                   have q12 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                   have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q4 :); have q6 := (Transfer.tr_eq _ _ (hnatCast n) _ _ _ q5 (@Transfer.tr_std q1 ℝ 0) :);
                                                   have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) q7 q5 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                   ρ.1.2 ≤ ρ.2) _ _ q8 :); have q11 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q6 q9) (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :); (Transfer.doneBase q1 _ q11 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :)
                                                 exact Transfer.doneClose _ _ q14); clear n mn; intro n); exact_mod_cast (show n=0 ∨ 1 ≤ n by omega)
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := b - a
     let q3 : (Hy ℝ) := hnatCast n
     let q4 := q2 / q3
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Op.inv q7 q3
     let q11 := Tropic.Step.one q7
     let q14 := Tropic.Op.sub q7 q11 q3
     let q15 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q11) fun h => q4) (Tropic.fork q7 2 (fun h => q3) fun h => q8)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q2)
       fun h => a) (Tropic.fork q7 6 (fun h => b) fun h => q14)) }
     let q21 := Tropic.Step.two q7
     have q22 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q2 _ (Tropic.spot_intro q7 q15 4 q2 15 rfl rfl) a _ (Tropic.spot_intro q7 q15 5 a 15 rfl rfl) b _
       (@Tropic.spot_intro q7 q15 6 b 15 rfl rfl) (@Tropic.Op.subRow q7 b a)))
     have q49 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))))) 15 rfl rfl
     have q51 := fun (q1 : ¬Scale.Mod G q4) => have q12 := (fun (q5 : Tropic.Good q7 false false q3) => have q9 := (Iff.mpr (Tropic.Step.inv_good q7 q3 q8 rfl false false) q5 :); have q10 := (Tropic.Step.prod_right _ q2 _ q4
       (Tropic.Op.divRow q7 q2 q3) q9 :); (Tropic.Step.cmp_z q7 (Scale.v G) q4 q11 q1 q10 :) :); have q13 := (Tropic.Step.cmp_link q7 (Scale.v G) q3 q11 mn q12 :); have q16 := (Tropic.Mag.ofInv _ _ _ _
       (Tropic.spot_intro q7 q15 2 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 3 q8 15 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q8) q12 :); have q17 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q16) :);
       have q18 := (Tropic.Mag.plus _ _ _ _ q17 _ (@Tropic.Mag.ofUnit q7 q15 _ _ (@Tropic.Mag.ofMul q7 q15 q2 _ (@Tropic.spot_intro q7 q15 4 q2 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q15 3 q8 15 rfl rfl) q4 _
       (@Tropic.spot_intro q7 q15 1 q4 15 rfl rfl) (Tropic.Op.divRow q7 q2 q3) (@Tropic.Step.cmp_z q7 _ q4 q11 q1))) :); have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _
       (@Tropic.spot_intro q7 _ 0 q11 15 rfl rfl))) _ q18 :); have q26 := (fun (q24 : Tropic.Good q7 false false q2) => have q25 := (Tropic.Step.prod_left q7 q2 q8 q4 (Tropic.Op.divRow q7 q2 q3) q24 :); (Tropic.Step.cmp_z q7
       (Scale.v G) q4 q11 q1 q25 :) :); have q31 := (@Iff.mp (1 ≤ q3) (Tropic.Good q7 true true q14) (Tropic.Op.leSub q7 q11 q3) (Tropic.Op.orElim _ _ this q12) :); have q32 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _
       (Tropic.spot_intro q7 q15 7 q14 15 rfl rfl) q31 :); have q36 := (fun (q29 : ¬Tropic.Cmp q7 q21 q11 q3) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q15 2 q3 15 rfl rfl) q29 :);
       have q33 := (Tropic.Lin.plus q7 q15 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q7 q15 _ q11 _ (@Tropic.Lin.radd q7 q15 q14 _ (@Tropic.spot_intro q7 q15 7 q14 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q15 2 q3 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q15 0 q11 15 rfl rfl)
       (@Tropic.Op.subRow q7 q11 q3))) _ q33 :); (Tropic.Lin.finish q7 q15 true q11 true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro q7 q15 0 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 15 7))))) q34 0 (@Tropic.checked q7 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q7) :) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q3 15 rfl rfl)
       (Classical.byContradiction q36) q13 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q40 := (fun (q23 : Tropic.Cmp q7 q21 q2 b) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 6 b 15 rfl rfl) _ _
       (Tropic.spot_intro q7 q15 0 q11 15 rfl rfl) mb (Tropic.Step.cmp_link _ _ _ _ q23 q26) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 4 q2 15 rfl rfl) _ _
       (Tropic.spot_intro q7 q15 6 b 15 rfl rfl) q23 q26 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q38 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q28 _ q37) :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q15 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q4 15 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q19 _ q38) (@Tropic.checked q7 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :);
       have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q15 6 b 15 rfl rfl) q40 :); have q45 := (fun (q20 : ¬Tropic.Cmp q7 q21 q2 a) => have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q7 q15 5 a 15 rfl rfl) q20 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q41 (Tropic.Pack.spot (Nat.pow 15 5)) q42 :); (Tropic.Lin.finish q7 q15 false q2 true
       (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q7 q15 4 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q43) 0
       (@Tropic.checked q7 q15 _ 15 rfl rfl) q26 :) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q26 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q15 5 a 15 rfl rfl) _ _
       (Tropic.spot_intro q7 q15 0 q11 15 rfl rfl) ma q46 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q7 q15 _ _ (@Tropic.Mag.weak q7 q15 _ q21 q2 _
       (Tropic.spot_intro q7 q15 4 q2 15 rfl rfl) a _ (Tropic.spot_intro q7 q15 5 a 15 rfl rfl) (Classical.byContradiction q45) q26 (Tropic.Mag.twoMark q7 (Scale.v G))) _ q37) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q15 0 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q4 15 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q19 _ q48) q49 :); (Tropic.Mag.finish _ _ q50 :)
     exact Classical.byContradiction q51)) mn

set_option maxHeartbeats 20000000 in
theorem legal_uniform : Legal (@uniform G) := by unfold uniform; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                                   fun J_5 r_4 x_5 a_5 => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_line J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
                                                                             (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                                             (plot_id J_5) :) :) :) :) :) :) :) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push
                                                                             ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_5) (Transfer.Prog.plot_read
                                                                             ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                                                             (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5)
                                                                             (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5) :) :) :) :) :)) (Plot.app
                                                                             (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                                             (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5) :) :) :) :) :) :)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ)
                                                                             (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app
                                                                             (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5) :) :) :) :))))) :) (Plot.app
                                                                             (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                                             (plot_id J_5) :) :) :) :) :) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 i))) :) (plot_proof fun i => uniform._proof_2 G (x (ieval r (ieval r_1 (ieval r_2
                                                                             (ieval r_3 (ieval r_4 i)))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (x_3 (ieval r_3 (ieval r_4 i)))
                                                                             (x_4 (ieval r_4 i)) (x_5 i)) :) (plot_proof fun i => x_5 i) :)

set_option maxHeartbeats 4000000 in
theorem uniform_mesh {b ma mb mn} (ab : a ≤ b) (hn : 0 < n) :
    (uniform G a b n ma mb mn).HasMesh a b ((b-a)/n) ((b-a)/n) := by
  unfold uniform
  have : 0 < (n : ℝˢ) := by exact_mod_cast hn
  conv => arg 3; rw [show b = a + n * ((b-a)/n) by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := fixed ℝ
                                                    let q3 : (Hy ℝ) := hnatCast n
                                                    let q4 := a + q3 * ((b - a) / q3)
                                                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q7 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q6 }
                                                    let q8 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                    have q9 := @Cash.Proof.cLeaf (Obj.El q2) q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) q9
                                                    have q11 := @Cash.Proof.azl (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) q10 q11
                                                    have q14 := fun (q5 : q3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q12 q5
                                                    let q16 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                                                    have q17 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q7 q16)
                                                    have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                    have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) (@Cash.Proof.normAtom (Obj.El q2) q7 (q3⁻¹)) q18
                                                    let q20 := Cash.Proof.pre q3 1 q16
                                                    have q21 := @Cash.Proof.cLeaf (Obj.El q2) q7 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne (Obj.El q2) q7) (Cash.Proof.normNeg _ _ _ q19 q21) (@Cash.Proof.aj _ _ _ _)
                                                    have q24 := fun (q15 : q3 * q3⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q15
                                                    have q25 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q7 q3)
                                                    have q26 := Or.imp q14 q24 (And.right (And.right (And.right q25)))
                                                    have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q7) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                                                    have q29 := @Cash.Proof.azr (Obj.El q2) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                    have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) q28 q29
                                                    have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 this
                                                    have q32 := @Cash.Proof.cLeaf (Obj.El q2) q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q34 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q27 q31 q32)
                                                    have q35 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q7 q20)
                                                    have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
                                                    have q37 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR (Obj.El q2) q7 q20)
                                                    have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                    let q39 := Cash.Proof.pre a 1 q20
                                                    let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
                                                    let q41 := Cash.Proof.pre b 1 q20
                                                    let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
                                                    have q43 := Cash.Proof.mulR _ _ _ _ _ _ q36 q38 (@Cash.Proof.ajs (Obj.El q2) q7 q40 q42)
                                                    let q44 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                    have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 q44) rfl
                                                    let q46 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                    have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q7 q46) rfl
                                                    let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                                                    let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
                                                    have q50 := Cash.Proof.mulR _ _ _ _ _ _ q45 q47 (@Cash.Proof.aj (Obj.El q2) q7 q48 q49)
                                                    let q51 := Cash.Proof.node q42 q48
                                                    let q52 := Cash.Proof.node q40 q49
                                                    have q53 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs (Obj.El q2) q7 q48 q42) (@Cash.Proof.ajs (Obj.El q2) q7 q49 q40) (@Cash.Proof.aj (Obj.El q2) q7 q51 q52)
                                                    have q54 := Cash.Proof.heqMul _ _ _ (Or.resolve_left q26 q34) (Cash.Proof.mulL _ _ _ _ _ _ q50 q43 q53)
                                                    have q56 := @Cash.Proof.cLeaf (Obj.El q2) q7 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 a) q56
                                                    let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
                                                    let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
                                                    have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 b) q57 (@Cash.Proof.ajs (Obj.El q2) q7 q58 q59)
                                                    have q61 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q7 q16)
                                                    have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q61 rfl
                                                    have q63 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL (Obj.El q2) q7 q16)
                                                    have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                                    have q65 := @Cash.Proof.ajs (Obj.El q2) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 q16)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 q16))
                                                    have q66 := Cash.Proof.normMul _ _ _ _ _ q60 (@Cash.Proof.normAtom (Obj.El q2) q7 (q3⁻¹)) (Cash.Proof.mulL _ _ _ _ _ _ q62 q64 q65)
                                                    have q67 := Eq.trans (@Cash.Rules.div_rule (Obj.El q2) q7 (b - a) q3) q66
                                                    have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR b _ _ _ 1 q17) rfl
                                                    have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR a _ _ _ 1 q17) rfl
                                                    have q70 := Cash.Proof.mulR _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj (Obj.El q2) q7 q42 q40)
                                                    have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 q3) q67 q70
                                                    have q72 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 a) q71 (@Cash.Proof.right0 _ _ q42 q40 q48 q51 _ (@Cash.Proof.ajs (Obj.El q2) q7 q48 q42)
                                                      (@Cash.Proof.aj _ _ q51 q40))
                                                    have q73 := @Cash.Proof.cLeaf (Obj.El q2) q7 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 b) q73
                                                    have q75 := Cash.Proof.normSub _ _ _ _ _ q72 q74 (@Cash.Proof.left1 _ _ q51 q40 q49 q52 _ (@Cash.Proof.aj _ _ q40 q49) (@Cash.Proof.aj (Obj.El q2) q7 q51 q52))
                                                    have q76 := fun (q55 : Cash.Proof.cmp Cash.Proof.Kind.gt b q4) => Cash.Proof.certify _ _ _ _ q75 q55
                                                    have q78 := @Cash.Proof.cLeaf (Obj.El q2) q7 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q79 := @Cash.Proof.cLeaf (Obj.El q2) q7 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
                                                    have q81 := @Cash.Proof.both (Obj.El q2) _ q42 q48 q80 q59 Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q56 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                                                    have q82 := Cash.Proof.both _ _ _ _ _ _ _ q81 q78 (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)
                                                    have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q7 b) (Cash.Proof.normNeg _ _ _ q72 q82) (@Cash.Proof.right1 _ _ _ _ q58 _ _ (@Cash.Proof.ajs _ _ q58 _)
                                                      (@Cash.Proof.aj _ _ _ _))
                                                    have q84 := fun (q77 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 b) => Cash.Proof.certify _ _ _ _ q83 q77
                                                    have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q41) (@Eq.refl Bool true)
                                                    have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q44) rfl
                                                    have q88 := @Cash.Proof.mulL (Obj.El q2) _ q42 q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q80 q59 (Cash.Proof.node q80 q59) q86 q87 (@Cash.Proof.aj (Obj.El q2) q7 q80 q59)
                                                    have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q39) (@Eq.refl Bool true)
                                                    have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q7 q46) rfl
                                                    let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                                                    have q92 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj (Obj.El q2) q7 q91 q58)
                                                    have q93 := @Cash.Proof.aj (Obj.El q2) q7 (Cash.Proof.node q80 q59) (Cash.Proof.node q91 q58)
                                                    have q94 := Cash.Proof.heqMul _ _ _ q54 (Cash.Proof.mulL _ _ _ _ _ _ q88 q92 q93)
                                                    have q96 := fun (q85 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q51 q52)) => have q95 := (Cash.Proof.hadd _ _ _ _ _ q85 q94 (@Cash.Proof.both _ _ q51 q52 _ _ _ _ _ q81
                                                      (@Cash.Proof.both _ _ q40 q49 q91 q58 _ _ _ q78 (@Cash.Proof.cLeaf _ _ q46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) (@Cash.Proof.azl
                                                      (Obj.El q2) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q95 :)
                                                    have q99 := fun (q1 : ¬b = q4) => have q97 := (Or.resolve_left (Or.imp q76 q84 (Cash.Proof.neCases _ _ _ q1)) q96 :); have q98 := (Cash.Proof.hadd _ _ _ _ _ q54 q97
                                                      (@Cash.Proof.both _ _ q51 q52 _ _ _ _ _ q81 (@Cash.Proof.both _ _ q40 q49 q91 q58 _ _ _ q78 (@Cash.Proof.cLeaf _ _ q46 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl
                                                      (Obj.El q2) q7 Cash.Proof.z)) (@Cash.Proof.azl (Obj.El q2) q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q98 :)
                                                    exact Classical.byContradiction q99)]
  exact line_mesh (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := b - a
                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                       have q5 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => a) (Tropic.fork q4 2 (fun h => b) fun h => Tropic.Op.sub q4 a b) }) 0 q2 9 rfl rfl
                       have q6 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => a) (Tropic.fork q4 2 (fun h => b) fun h => Tropic.Op.sub q4 a b) }) 1 a 9 rfl rfl
                       have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => a) (Tropic.fork q4 2 (fun h => b) fun h => Tropic.Op.sub q4 a b) }) 2 b 9 rfl rfl
                       have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 b a)
                       have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) _ _ q7 _ _ q6 (Tropic.Op.subRow q4 a b)
                       have q10 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                       have q11 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => a) (Tropic.fork q4 2 (fun h => b) fun h => Tropic.Op.sub q4 a b) }) 3 (Tropic.Op.sub q4 a b) 9 rfl rfl
                       have q12 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 a b)) (Tropic.Op.leSub q4 a b) ab
                       have q13 := Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q11 q12)
                       have q17 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => a) (Tropic.fork q4 2 (fun h => b) fun h => Tropic.Op.sub q4 a b) }) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.swap (Tropic.Pack.times
                         (Tropic.Pack.spot (Nat.pow 9 0)) 1))) 9 rfl rfl
                       have q19 := fun (q1 : ¬0 ≤ q2 / hnatCast n) => have q16 := (fun (q14 : Tropic.Good q4 true false q2) => have q15 := (Tropic.Step.prod_sign q4 q2 (Tropic.Op.inv q4 (hnatCast n)) (q2 / hnatCast n)
                         (Tropic.Op.divRow q4 q2 (hnatCast n)) false false q14 (@Iff.mpr _ _ (@Tropic.Step.inv_good q4 _ _ rfl _ _) (@trop_hnatCast n)) :); (q1 q15 :) :);
                         (Tropic.Lin.finish q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2) fun h => a) (Tropic.fork q4 2 (fun h => b) fun h => Tropic.Op.sub q4 a b) }) true q2 false (Tropic.Pack.spot
                            (Nat.pow 9 0)) q5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 9 3)))) q13 0 q17 q16 :)
                       exact Classical.byContradiction q19))

def meshCount (a b d : ℝˢ) := max (hnceil ((b-a)/d)) 1

theorem meshCount_spec {b d : ℝˢ} (ab : a ≤ b) (p : 0 < d) :
    0 < meshCount a b d ∧
    (meshCount a b d : ℝˢ) ≤ (b-a)/d + 1 ∧
    min (b-a) (d/2) ≤ (b-a) / meshCount a b d ∧
    (b-a) / meshCount a b d ≤ d := by
  (suffices q0 : ∀ {a b : ℝ}, a ≤ b → ∀ {d : ℝ}, 0 < d → 0 < max ⌈(b - a) / d⌉₊ 1 ∧ Nat.cast (max ⌈(b - a) / d⌉₊ 1) ≤ (b - a) / d + 1 ∧ min (b - a) (d / Nat.cast 2) ≤ (b - a) / Nat.cast (max ⌈(b - a) / d⌉₊ 1) ∧ (b - a) / Nat.cast
     (max ⌈(b - a) / d⌉₊ 1) ≤ d from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q20 := b - a
      let q21 := q20 / d
      have q22 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q20 d
      have q35 := @hnatCast._proof_1 ℝ Real.instNatCast (meshCount a b d)
      let q37 : (Hy ℝ) := hnatCast (meshCount a b d)
      have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q43 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv d 2
      have q49 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q20 q37
      have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 a q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q64 := (fun
        (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 b q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q8 :); have q63 := (fun
        (q10 : Reidx q1) (q11 : ∀ (i : ShelfModel.Sample), q2 (q10.run i) ≤ q5 (q10.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q10.stage)
        (@Transfer.tr_std q10.stage ℝ 0) :); have q61 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q10.stage d q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ d _ q12 q14 q13 :);
        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q15 :); have q60 := (fun (q17 : Reidx q10.stage) (q18 : ∀ (i : ShelfModel.Sample), 0 < q12 (q17.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage ℕ 0) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ b _ (fun i => q5 (q10.run (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q6 q10) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q2 (q10.run (q17.run i))) q23 (Rep.reidx (Rep.reidx q3 q10) q17) :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub b a) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q20 _ (fun i => q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ d _ (fun i => q12 (q17.run i)) q26 (Rep.reidx q13 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q21 _
        (fun i => (q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i))) / q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q27) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _
        (hnceil._proof_1 q21) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hnceil q21) _ (fun i => ⌈(q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i))) / q12 (q17.run i)⌉₊)
        (@Transfer.Prog.models_empty q17.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q30 (@Transfer.tr_std q17.stage ℕ 1) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMaxHy._proof_1 ℕ Nat.instMax (hnceil q21) 1) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (meshCount a b d) _ (fun i => max ⌈(q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i))) / q12
        (q17.run i)⌉₊ 1) q19 q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q33 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ q35 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q17.stage) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q37 _ (fun i => Nat.cast (max ⌈(q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i))) / q12 (q17.run i)⌉₊ 1))
        (@Transfer.Prog.models_empty q17.stage) q36 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q21 1) _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q28 (@Transfer.tr_std _ ℝ _)) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q21 + 1) _ (fun i => (q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i))) / q12 (q17.run i) + 1) q38 q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ d _ (fun i => q12 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q13 q17) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ 2 _ (fun i => Nat.cast 2) q44 (@Transfer.tr_std q17.stage ℝ (Nat.cast 2)) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (d / 2) _ (fun i => q12 (q17.run i) / Nat.cast 2) q26
        (Transfer.Prog.rep_read _ _ _ _ _ q43 _ q45) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinHy._proof_1 ℝ Real.instMin q20 (d / 2)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (min q20 (d / 2)) _
        (fun i => min (q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i))) (q12 (q17.run i) / Nat.cast 2)) (@Transfer.Prog.models_empty q17.stage) q47 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ q49 _
        (@Transfer.Prog.models_push _ _ _ q4 _ q37 _ _ q26 q36) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q20 / q37) _ (fun i => (q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i))) / Nat.cast (max ⌈(q5 (q10.run
        (q17.run i)) - q2 (q10.run (q17.run i))) / q12 (q17.run i)⌉₊ 1)) q48 q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q20 / q37) _
        (fun i => (q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i))) / Nat.cast (max ⌈(q5 (q10.run (q17.run i)) - q2 (q10.run (q17.run i))) / q12 (q17.run i)⌉₊ 1)) (@Transfer.Prog.models_empty q17.stage) q50 :);
        have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ d _ (fun i => q12 (q17.run i)) q53 (Rep.reidx q13 q17) :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q54 :);
        have q56 := (Transfer.tr_and _ _ _ _ q41 (Transfer.tr_and _ _ _ _ q52 q55) :); have q58 := (fun (q57 : ShelfModel.Sample) => q0 (q11 (q17.run q57)) (q18 q57) :); have q59 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q34 q56) q58 :); (Transfer.doneBase q17.stage _ q59 :) :); (Transfer.dischargeProof _ _ _ p _ q16 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℝ) q61 :) :);
        (Transfer.dischargeProof _ _ _ ab _ q9 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q66 :)
      exact Transfer.doneClose _ _ q68); clear a meshCount_spec b d ab p; intro a b ab d p)
  have e : 0 ≤ (b-a)/d := div_nonneg (sub_nonneg.mpr ab) p.le
  have l := Nat.le_ceil ((b-a)/d)
  have u := Nat.ceil_lt_add_one e
  refine ⟨by omega,?_⟩
  rcases le_or_gt ⌈(b-a)/d⌉₊ 1 with h|h
  · rw [max_eq_right h]; push_cast at *
    have : (⌈(b-a)/d⌉₊ : ℝ) ≤ 1 := by exact_mod_cast h
    rw [div_one]
    exact ⟨by linarith,min_le_left ..,(div_le_one p).mp (l.trans this)⟩
  · have : (2 : ℝ) ≤ ⌈(b-a)/d⌉₊ := by exact_mod_cast h
    rw [max_eq_left h.le]; push_cast
    refine ⟨u.le, le_trans (min_le_right ..) ?_, ?_⟩
    · rw [le_div_iff₀ (by linarith)]
      have v : (⌈(b-a)/d⌉₊ : ℝ)/2 ≤ (b-a)/d := by linarith
      rw [le_div_iff₀ p] at v; linarith
    · rwa [div_le_iff₀ (by linarith), mul_comm, ← div_le_iff₀ p]

def mesh (G : Scale) (a b d : ℝˢ) (ab : a ≤ b) (p : 0 < d)
    (ma : G.Mod a) (mb : G.Mod b)
    (md : G.Mod d⁻¹) :=
  uniform G a b (meshCount a b d) ma mb (by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 : (Hy ℝ) := hnatCast (meshCount a b d)
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := Tropic.Op.inv q5 d
                                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) d) p (@Iff.mp _ _
                                               (@Tropic.Step.inv_good q5 d q6 rfl _ _) (@Tropic.Step.of_zero q5 q6 _ q3))
                                             let q9 := Tropic.Step.one q5
                                             let q11 := Tropic.Step.two q5
                                             have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             let q13 := Tropic.Op.inv q5 2
                                             let q14 := b - a
                                             let q15 := q14 / d
                                             let q16 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => q13) (Tropic.fork q5 3 (fun h =>
                                                                                q15) fun h => q15 + 1))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q2 (q15 + 1)) fun h => q14) (Tropic.fork q5 7 (fun h => q6)
                                               (Tropic.fork q5 8 (fun h => b) fun h => a))) }
                                             have q17 := Tropic.spot_intro q5 q16 5 (Tropic.Op.sub q5 q2 (q15 + 1)) 15 rfl rfl
                                             have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 4 (q15 + 1) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 (q15 + 1))
                                             have q19 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                             have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl) _ _ q19
                                             have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 15 rfl rfl) q9 _ (@Tropic.spot_intro q5 _ 0 q9 15 rfl rfl) _ _
                                               (@Tropic.spot_intro q5 _ 4 _ 15 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
                                             have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl)
                                             have q24 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q23)
                                             have q28 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q14 _ (Tropic.spot_intro q5 q16 6 q14 15 rfl rfl) a _
                                               (Tropic.spot_intro q5 q16 9 a 15 rfl rfl) b _ (@Tropic.spot_intro q5 q16 8 b 15 rfl rfl) (@Tropic.Op.subRow q5 b a)))
                                             have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 7 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl) md q8 (Tropic.Mag.rootMark q5 (Scale.v G))
                                             have q48 := fun (q46 : ¬Tropic.Good q5 true false q6) => @Iff.mp (0 < d) (¬Tropic.Good q5 true true d) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) d) p (@Iff.mp _ _
                                               (@Tropic.Step.inv_good q5 d q6 rfl _ _) (@Tropic.Step.sign_cover q5 q6 q46))
                                             have q61 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (q15 + 1))) (Tropic.Op.leSub q5 q2 (q15 + 1)) (@And.left _ _ (@And.right _ _ (@meshCount_spec a b d ab p)))
                                             have q66 := Tropic.Step.inv_good q5 q2 (Tropic.Op.inv q5 q2) rfl false false
                                             have q67 := Tropic.Step.inv_good q5 q2 (Tropic.Op.inv q5 q2) rfl true false
                                             have q78 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2) (Tropic.Pack.swap
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 2))) 2))) 15 rfl rfl
                                             have q80 := fun (q75 : ¬Tropic.Cmp q5 q11 q13 q9) => have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ _
                                               (@Tropic.Lin.ofZero q5 q16 _ q13 _ (@Tropic.Lin.rzNeg q5 q16 _ q20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q76 :);
                                               (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ q77 1 q78 (Tropic.Op.scalePos _ _ _ _ q19) :)
                                             have q83 := fun (q81 : Tropic.Good q5 false false q13) => Tropic.Op.scalePos _ _ _ _ q19 (Tropic.Step.of_zero _ _ true q81)
                                             have q84 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl) (Classical.byContradiction q80) q83 (Tropic.Mag.twoMark q5
                                               (Scale.v G))
                                             have q85 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 2)))))) 15 rfl rfl
                                             have q87 := fun (q1 : ¬Scale.Mod G q2) => have q58 := (fun (q22 : Tropic.Promo q5 true q2 q15) => have q25 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q22)
                                               (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) :); have q26 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q16 6 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 7 q6 15 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q16 3 q15 15 rfl rfl) (Tropic.Op.divRow q5 q14 d) q25 :); have q33 := (fun (q30 : Tropic.Good q5 false false q14) => have q31 := (Tropic.Step.prod_left q5 q14 q6 q15
                                               (Tropic.Op.divRow q5 q14 d) q30 :); (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q22) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) q31 :) :); have q36 := (Tropic.Mag.ofUnit _ _
                                               (Scale.v G) _ q26 :); have q41 := (fun (q29 : Tropic.Promo q5 true q14 b) => have q34 := (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q29) q33 :);
                                               have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl) mb q34 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                                               have q37 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q36 _ q35) :); have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q11 q2 _
                                               (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q16 3 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q22) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1)
                                               (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q16 _ q11 q14 _ (Tropic.spot_intro q5 q16 6 q14 15 rfl rfl) b _ (Tropic.spot_intro q5 q16 8 b 15 rfl rfl)
                                               (Tropic.Step.promo_cmp _ _ _ _ q29) q33 (@Tropic.Mag.twoMark q5 _))) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q1 (Tropic.Step.cmp_link q5 (Scale.v G) q6 q9 md q8) _ (Tropic.Mag.plus _ _ _ _ q37 _ q39) (@Tropic.checked q5 q16 _ 15 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 8 b 15 rfl rfl) q41 :); have q50 := (fun (q45 : Tropic.Good q5 true true q14) =>
                                               have q49 := (Tropic.Step.prod_sign q5 q14 q6 q15 (Tropic.Op.divRow q5 q14 d) true false q45 (Classical.byContradiction q48) :); (Tropic.Step.promo_sign _ _ _ _ q22 q49 :) :); have q52 := (fun
                                               (q27 : ¬Tropic.Promo q5 false q14 a) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 a 15 rfl rfl) q27 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 15 8))) q42 (Tropic.Pack.spot (Nat.pow 15 9)) q43 :); (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 15 6))
                                               (Tropic.spot_intro q5 q16 6 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 9)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.spot (Nat.pow 15 9))))
                                               (Tropic.Lin.plus _ _ _ _ _ q28 _ q44) 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :);
                                               have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 9 a 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl) ma (Tropic.Step.cmp_link _ q11 _ _ q53 q33)
                                               (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q55 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q36 _ q54) :); have q56 := (Tropic.Mag.plus _ _ _ _ q38 _
                                               (@Tropic.Mag.plus q5 q16 _ _ (@Tropic.Mag.weak q5 q16 _ q11 q2 _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q15 _ (Tropic.spot_intro q5 q16 3 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q22)
                                               (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q16 _ q11 q14 _ (Tropic.spot_intro q5 q16 6 q14 15 rfl rfl) a _
                                               (Tropic.spot_intro q5 q16 9 a 15 rfl rfl) q53 q33 (@Tropic.Mag.twoMark q5 _))) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q1 (Tropic.Step.cmp_link q5 (Scale.v G) q6 q9 md q8) _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) (@Tropic.checked q5 q16 _ 15 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q15 15 rfl rfl) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _
                                               (Tropic.Lin.ofZero _ _ true q2 _ q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q59 :); have q71 := (fun (q65 : Tropic.Good q5 true true q2) => have q68 := (Iff.mpr
                                               (@Tropic.Step.inv_good q5 q2 _ rfl _ _) q65 :); have q69 := (Tropic.Step.sign_zero _ _ (Iff.mpr q67 (trop_hnatCast (meshCount a b d))) q68 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1
                                               (Iff.mp q66 q69) :) :); have q73 := (fun (q10 : ¬Tropic.Cmp q5 q11 q2 q13) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) q10 :);
                                               have q63 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q62 2 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
                                               (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q17 q61) _ q63 :); (Tropic.Lin.finish q5 q16 true q2 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q2 15 rfl rfl) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1))))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2)))
                                               (Tropic.Lin.plus _ _ _ _ _ q60 _ q64) 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q71 :) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) _ _
                                               (Tropic.spot_intro q5 q16 2 q13 15 rfl rfl) (Classical.byContradiction q73) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                               have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q2 15 rfl rfl) q1 (Tropic.Step.cmp_link q5 (Scale.v G) q6 q9 md q8) _
                                               (Tropic.Mag.plus _ _ _ _ q74 _ q84) q85 :); (Tropic.Mag.finish _ _ q86 :)
                                             exact Classical.byContradiction q87))

theorem legal_mesh : Legal (@mesh G) := by unfold mesh; (set_option backward.isDefEq.respectTransparency false in
                                                         let q5 := fixed ℝ
                                                         let q7 := internalSpace Dyn
                                                         let q20 := trivialSpace Unit
                                                         have q89 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q90 : Tropic.Kit := { K := Obj.El q5, field := instFieldHy, order := instLinearOrderHy, strict := q89 }
                                                         let q94 := Tropic.Step.one q90
                                                         let q97 := Tropic.Step.two q90
                                                         have q98 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q99 := Tropic.Op.inv q90 2
                                                         let q100 := fun (h : ℕ) => q94
                                                         let q101 := fun (h : ℕ) => q99
                                                         have q108 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q90 2)
                                                         have q175 := fun (q173 : Tropic.Good q90 false false q99) => Tropic.Op.scalePos _ _ _ _ q108 (Tropic.Step.of_zero _ _ true q173)
                                                         have q271 : (∀ (q183 q184 q185 : Obj.El q5), q183 ≤ q184 → 0 < q185 → Scale.Mod G q183 → Scale.Mod G q184 → Scale.Mod G q185⁻¹ → Scale.Mod G (hnatCast
                                                           (meshCount q183 q184 q185))) := fun (q183 : Obj.El q5) (q184 : Obj.El q5) (q185 : Obj.El q5) (q186 : q183 ≤ q184) (q187 : 0 < q185) (q188 : Scale.Mod G q183)
                                                           (q189 : Scale.Mod G q184) (q190 : Scale.Mod G q185⁻¹) => let q192 : (Hy ℝ) := hnatCast (meshCount q183 q184 q185); let q194 := (Tropic.Op.inv q90 q185 :); have q196 := (fun
                                                           (q193 : Tropic.Good q90 false false q194) => @Iff.mp (0 < q185) (¬Tropic.Good q90 true true q185) (Tropic.Op.ltNot q90 (Tropic.Step.zero q90) q185) q187 (@Iff.mp _ _
                                                           (@Tropic.Step.inv_good q90 q185 q194 rfl _ _) (@Tropic.Step.of_zero q90 q194 _ q193)) :); have q197 := (Tropic.Step.cmp_link q90 (Scale.v G) q194 q94 q190 q196 :);
                                                           let q199 := (q184 - q183 :); let q200 := (q199 / q185 :); let q201 := (q200 + 1 :); let q202 := (Tropic.Op.sub q90 q192 q201 :);
                                                           let q203 : (Tropic.Basis q90) := { base := 15, env := Tropic.fork q90 4 (Tropic.fork q90 1 (Tropic.fork q90 0 q100 fun h => q192) (Tropic.fork q90 2 q101 (Tropic.fork q90 3
                                                                                                (fun h => q200) fun h => q201))) (Tropic.fork q90 6 (Tropic.fork q90 5 (fun h => q202) fun h => q199) (Tropic.fork q90 7 (fun h => q194)
                                                           (Tropic.fork q90 8 (fun h => q184) fun h => q183))) }; have q204 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q90 q203 3 q200 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) _ _ (Tropic.spot_intro q90 q203 4 q201 15 rfl rfl) (@Eq.refl (Obj.El q5) q201) :); have q205 := (Tropic.Lin.radd _ _ _ _
                                                           (Tropic.spot_intro q90 q203 5 q202 15 rfl rfl) _ _ (Tropic.spot_intro q90 q203 4 q201 15 rfl rfl) _ _ (Tropic.spot_intro q90 q203 1 q192 15 rfl rfl)
                                                           (Tropic.Op.subRow q90 q192 q201) :); have q206 := (Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q90 q203 2 q99 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) _ _ q108 :); have q207 := (Tropic.Lin.rzPlus _ _ _ q204 _ (Tropic.Lin.rzPlus _ _ _ q205 _ q206) :);
                                                           have q209 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) :); have q210 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q209) :);
                                                           have q214 := (Tropic.Lin.ofZero _ _ true q199 _ (@Tropic.Lin.rzNeg q90 q203 _ (@Tropic.Lin.radd q90 q203 q199 _ (Tropic.spot_intro q90 q203 6 q199 15 rfl rfl) q183 _
                                                           (Tropic.spot_intro q90 q203 9 q183 15 rfl rfl) q184 _ (@Tropic.spot_intro q90 q203 8 q184 15 rfl rfl) (@Tropic.Op.subRow q90 q184 q183))) :); have q233 := (fun
                                                           (q231 : ¬Tropic.Good q90 true false q194) => @Iff.mp (0 < q185) (¬Tropic.Good q90 true true q185) (Tropic.Op.ltNot q90 (Tropic.Step.zero q90) q185) q187 (@Iff.mp _ _
                                                           (@Tropic.Step.inv_good q90 q185 q194 rfl _ _) (@Tropic.Step.sign_cover q90 q194 q231)) :); have q246 := (@Iff.mp _ (Tropic.Good q90 true true q202) (Tropic.Op.leSub q90 q192 q201)
                                                           (@And.left _ _ (@And.right _ _ (@meshCount_spec q183 q184 q185 q186 q187))) :); have q247 := (Tropic.Lin.ofGood _ _ _ q192 _ _ _
                                                           (Tropic.spot_intro q90 q203 5 q202 15 rfl rfl) q246 :); have q252 := (Tropic.Step.inv_good q90 q192 (Tropic.Op.inv q90 q192) rfl false false :);
                                                           have q253 := (Tropic.Step.inv_good q90 q192 (Tropic.Op.inv q90 q192) rfl true false :); have q254 := (Iff.mpr q253 (trop_hnatCast (meshCount q183 q184 q185)) :);
                                                           have q265 := (Tropic.checked q90 q203 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2)
                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2))) 15 rfl rfl :); have q267 := (fun (q262 : ¬Tropic.Cmp q90 q97 q99 q94) =>
                                                           have q263 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) q262 :); have q264 := (Tropic.Lin.plus _ _ _ _ _
                                                           (@Tropic.Lin.ofZero q90 q203 _ q99 _ (@Tropic.Lin.rzNeg q90 q203 _ q206)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q263 :); (Tropic.Lin.finish _ _ _ _ true _
                                                           (Tropic.spot_intro q90 q203 2 q99 15 rfl rfl) _ q264 1 q265 (Tropic.Op.scalePos _ _ _ _ q108) :) :); have q268 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q90 q203 2 q99 15 rfl rfl) _ _ (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) (Classical.byContradiction q267) q175 (Tropic.Mag.twoMark q90 (Scale.v G)) :);
                                                           have q270 := (fun (q191 : ¬Scale.Mod G q192) => have q243 := (fun (q208 : Tropic.Promo q90 true q192 q200) => have q211 := (Tropic.Step.cmp_link _ q97 _ _
                                                           (Tropic.Step.promo_cmp _ _ _ _ q208) (Tropic.Step.cmp_z q90 (Scale.v G) q192 q94 q191) :); have q212 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q90 q203 6 q199 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q90 q203 7 q194 15 rfl rfl) _ _ (Tropic.spot_intro q90 q203 3 q200 15 rfl rfl) (Tropic.Op.divRow q90 q199 q185) q211 :); have q219 := (fun
                                                           (q216 : Tropic.Good q90 false false q199) => have q217 := (Tropic.Step.prod_left q90 q199 q194 q200 (Tropic.Op.divRow q90 q199 q185) q216 :); (Tropic.Step.cmp_link _ q97 _ _
                                                           (Tropic.Step.promo_cmp _ _ _ _ q208) (Tropic.Step.cmp_z q90 (Scale.v G) q192 q94 q191) q217 :) :); have q222 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q212 :); have q226 := (fun
                                                           (q215 : Tropic.Promo q90 true q199 q184) => have q220 := (Tropic.Step.cmp_link _ q97 _ _ (Tropic.Step.promo_cmp _ _ _ _ q215) q219 :); have q221 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q90 q203 8 q184 15 rfl rfl) _ _ (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) q189 q220 (Tropic.Mag.rootMark q90 (Scale.v G)) :);
                                                           have q223 := (Tropic.Mag.plus _ _ _ _ q210 _ (Tropic.Mag.plus _ _ _ _ q222 _ q221) :); have q224 := (Tropic.Mag.plus _ _ _ _ q223 _ (@Tropic.Mag.plus q90 q203 _ _
                                                           (@Tropic.Mag.weak q90 q203 _ _ q194 _ (Tropic.spot_intro q90 q203 7 q194 15 rfl rfl) q94 _ (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) q190 q196 (Tropic.Mag.rootMark q90
                                                           (Scale.v G))) _ (@Tropic.Mag.plus q90 q203 _ _ (@Tropic.Mag.weak q90 q203 _ q97 q192 _ (Tropic.spot_intro q90 q203 1 q192 15 rfl rfl) q200 _
                                                           (Tropic.spot_intro q90 q203 3 q200 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q208) (Tropic.Step.cmp_z q90 (Scale.v G) q192 q94 q191) (Tropic.Mag.twoMark q90 (Scale.v G))) _
                                                           (@Tropic.Mag.weak q90 q203 _ q97 q199 _ (Tropic.spot_intro q90 q203 6 q199 15 rfl rfl) q184 _ (Tropic.spot_intro q90 q203 8 q184 15 rfl rfl)
                                                           (Tropic.Step.promo_cmp _ _ _ _ q215) q219 (Tropic.Mag.twoMark q90 (Scale.v G))))) :); have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q90 q203 1 q192 15 rfl rfl) q191 q197 _ q224 (@Tropic.checked q90 q203 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q225 :) :);
                                                           have q227 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q90 q203 8 q184 15 rfl rfl) q226 :); have q235 := (fun (q230 : Tropic.Good q90 true true q199) =>
                                                           have q234 := (Tropic.Step.prod_sign q90 q199 q194 q200 (Tropic.Op.divRow q90 q199 q185) true false q230 (Classical.byContradiction q233) :);
                                                           (Tropic.Step.promo_sign _ _ _ _ q208 q234 :) :); have q237 := (fun (q213 : ¬Tropic.Promo q90 false q199 q183) => have q228 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                           (Tropic.spot_intro q90 q203 9 q183 15 rfl rfl) q213 :); have q229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q227 (Tropic.Pack.spot
                                                           (Nat.pow 15 9)) q228 :); (Tropic.Lin.finish q90 q203 true q199 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q90 q203 6 q199 15 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Lin.plus _ _ _ _ _ q214 _ q229) 0
                                                           (@Tropic.checked q90 q203 _ 15 rfl rfl) q235 :) :); have q238 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q237) :); have q239 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q90 q203 9 q183 15 rfl rfl) _ _ (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) q188 (Tropic.Step.cmp_link _ q97 _ _ q238 q219) (Tropic.Mag.rootMark q90
                                                           (Scale.v G)) :); have q240 := (Tropic.Mag.plus _ _ _ _ q210 _ (Tropic.Mag.plus _ _ _ _ q222 _ q239) :); have q241 := (Tropic.Mag.plus _ _ _ _ q240 _ (@Tropic.Mag.plus q90 q203 _ _
                                                           (@Tropic.Mag.weak q90 q203 _ _ q194 _ (Tropic.spot_intro q90 q203 7 q194 15 rfl rfl) q94 _ (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) q190 q196 (Tropic.Mag.rootMark q90
                                                           (Scale.v G))) _ (@Tropic.Mag.plus q90 q203 _ _ (@Tropic.Mag.weak q90 q203 _ q97 q192 _ (Tropic.spot_intro q90 q203 1 q192 15 rfl rfl) q200 _
                                                           (Tropic.spot_intro q90 q203 3 q200 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q208) (Tropic.Step.cmp_z q90 (Scale.v G) q192 q94 q191) (Tropic.Mag.twoMark q90 (Scale.v G))) _
                                                           (@Tropic.Mag.weak q90 q203 _ q97 q199 _ (Tropic.spot_intro q90 q203 6 q199 15 rfl rfl) q183 _ (Tropic.spot_intro q90 q203 9 q183 15 rfl rfl) q238 q219 (Tropic.Mag.twoMark q90
                                                           (Scale.v G))))) :); have q242 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q90 q203 0 q94 15 rfl rfl) _ _ (Tropic.spot_intro q90 q203 1 q192 15 rfl rfl) q191 q197 _ q241
                                                           (@Tropic.checked q90 q203 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q242 :) :); have q244 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                           (Tropic.spot_intro q90 q203 3 q200 15 rfl rfl) q243 :); have q245 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q192 _ q207) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 15 3))) q244 :); have q258 := (fun (q251 : Tropic.Good q90 true true q192) => have q255 := (Iff.mpr (@Tropic.Step.inv_good q90 q192 _ rfl _ _) q251 :);
                                                           have q256 := (Iff.mp q252 (Tropic.Step.sign_zero _ _ q254 q255) :); (Tropic.Step.cmp_z q90 (Scale.v G) q192 q94 q191 q256 :) :); have q260 := (fun
                                                           (q198 : ¬Tropic.Cmp q90 q97 q192 q99) => have q248 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q90 q203 2 q99 15 rfl rfl) q198 :);
                                                           have q249 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q248 2 :); have q250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 15 5))) q247 _ q249 :); (Tropic.Lin.finish q90 q203 true q192 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q90 _ 1 q192 15 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1)))))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 15 2))) 2))) (Tropic.Lin.plus _ _ _ _ _ q245 _ q250) 0 (@Tropic.checked q90 q203 _ 15 rfl rfl) q258 :) :); have q261 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q90 q203 1 q192 15 rfl rfl) _ _ (Tropic.spot_intro q90 q203 2 q99 15 rfl rfl) (Classical.byContradiction q260) (Tropic.Step.cmp_z q90 (Scale.v G) q192 q94 q191)
                                                           (Tropic.Mag.twoMark q90 (Scale.v G)) :); have q269 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q90 _ 0 q94 15 rfl rfl) _ _
                                                           (@Tropic.spot_intro q90 _ 1 q192 15 rfl rfl) q191 q197 _ (Tropic.Mag.plus _ _ _ _ q261 _ q268) (@Tropic.checked q90 q203 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q269 :) :);
                                                           (Classical.byContradiction q270 :)
                                                         let q276 := Space.hom q20 (Space.hom q20 q7)
                                                         let q279 := Space.hom q20 q276
                                                         let q282 := Space.hom q20 q279
                                                         let q285 := Space.hom q20 q282
                                                         let q288 := Space.hom q7 q285
                                                         exact fun (q1 : Probe) => have q290 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El q5) (q6 : Plot q4) => have q287 := (fun (q8 : Probe)
                                                           (q9 : Obj.El (Arr q8.obj q2.obj)) (q10 : Obj.El q8.obj → Obj.El q5) (q11 : Plot q10) => have q284 := (fun (q12 : Probe) (q13 : Obj.El (Arr q12.obj q8.obj))
                                                           (q14 : Obj.El q12.obj → Obj.El q5) (q15 : Plot q14) => have q281 := (fun (q16 : Probe) (q17 : Obj.El (Arr q16.obj q12.obj)) (q18 : ∀ (j : Obj.El q16.obj), q4 (ieval q9 (ieval q13
                                                           (ieval q17 j))) ≤ q10 (ieval q13 (ieval q17 j))) (q19 : Plot q18) => have q278 := (fun (q21 : Probe) (q22 : Obj.El (Arr q21.obj q16.obj)) (q23 : ∀ (j : Obj.El q21.obj), 0 < q14
                                                           (ieval q17 (ieval q22 j))) (q24 : Plot q23) => have q275 := (fun (q25 : Probe) (q26 : Obj.El (Arr q25.obj q21.obj)) (q27 : ∀ (j : Obj.El q25.obj), Scale.Mod G (q4 (ieval q9
                                                           (ieval q13 (ieval q17 (ieval q22 (ieval q26 j))))))) (q28 : Plot q27) => have q273 := (fun (q29 : Probe) (q30 : Obj.El (Arr q29.obj q25.obj))
                                                           (q31 : ∀ (j : Obj.El q29.obj), Scale.Mod G (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 j))))))) (q32 : Plot q31) => have q182 := (fun (q33 : Probe) (q34 : Obj.El
                                                           (Arr q33.obj q29.obj)) (q35 : ∀ (j : Obj.El q33.obj), Scale.Mod G (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 j))))))⁻¹) (q36 : Plot q35) => have q37 := (Plot.app
                                                           (@legal_ieval_const q33.obj q29.obj q34 q33) (plot_id q33) :); have q38 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q33) q37 :); have q39 := (Plot.app
                                                           (@legal_ieval_const q25.obj q21.obj q26 q33) q38 :); have q40 := (Plot.app (@legal_ieval_const q21.obj q16.obj q22 q33) q39 :); have q41 := (Plot.app
                                                           (@legal_ieval_const q16.obj q12.obj q17 q33) q40 :); have q42 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q33) q41 :); have q43 := (Plot.app
                                                           (@legal_ieval_const q8.obj q2.obj q9 q33) q42 :); have q44 := (Plot.app (@legal_uniform G q33) (Plot.app (Plot.asLegal q6 q33) q43) :); have q45 := (Plot.app q44 (Plot.app
                                                           (Plot.asLegal q11 q33) q42) :); have q50 : (∀ (q46 : Obj.El q33.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                                             ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (hnceil ((q10 (ieval q13
                                                                                             (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q46)))))) - q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30
                                                                                             (ieval q34 q46)))))))) / q14 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q46)))))))) 1) (fixed ℕ)) := (fun (q46 : Obj.El q33.obj) =>
                                                           let q47 := (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q46)))) :); let q48 := (ieval q13 q47 :); (@instMaxHy._proof_1 ℕ Nat.instMax (hnceil ((q10 q48 - q4
                                                           (ieval q9 q48)) / q14 q47)) 1 :) :); have q51 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q33 :);
                                                           have q56 : (∀ (q52 : Obj.El q33.obj), Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (fun ρ => ⌈ρ.2⌉₊) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q5 Transfer.Prog.empty ((q10
                                                             (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q52)))))) - q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q52)))))))) / q14
                                                             (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q52))))))) (fixed ℕ)) := (fun (q52 : Obj.El q33.obj) => let q53 := (ieval q17 (ieval q22 (ieval q26 (ieval q30
                                                           (ieval q34 q52)))) :); let q54 := (ieval q13 q53 :); (hnceil._proof_1 ((q10 q54 - q4 (ieval q9 q54)) / q14 q53) :) :);
                                                           have q61 : (∀ (q57 : Obj.El q33.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                                             ℝ) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q5 Transfer.Prog.empty (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q57)))))) - q4 (ieval q9 (ieval q13
                                                             (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q57))))))))) (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q57))))))) q5) := (fun (q57 : Obj.El q33.obj) =>
                                                           let q58 := (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q57)))) :); let q59 := (ieval q13 q58 :); (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q10 q59 - q4
                                                           (ieval q9 q59)) (q14 q58) :) :); have q65 : (∀ (q62 : Obj.El q33.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.push
                                                                                              ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q5 Transfer.Prog.empty (q10 (ieval q13 (ieval q17 (ieval q22
                                                                                              (ieval q26 (ieval q30 (ieval q34 q62)))))))) (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30
                                                                                              (ieval q34 q62))))))))) q5) := (fun (q62 : Obj.El q33.obj) => let q63 := (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30
                                                           (ieval q34 q62))))) :); (@instSubHy._proof_1 ℝ Real.instSub (q10 q63) (q4 (ieval q9 q63)) :) :); have q66 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q65
                                                           (@Transfer.Prog.plot_push q33 _ _ _ _ _ (@Transfer.Prog.plot_push q33 (PUnit.{1}) _ _ _ _ q51 (Plot.app (Plot.asLegal q11 q33) q42)) (Plot.app (Plot.asLegal q6 q33) q43)) :);
                                                           have q67 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q51 q66) (Plot.app (Plot.asLegal q15 q33) q41) :); have q68 := (Transfer.Prog.plot_push _
                                                           (fun ρ => ℝ) q51 (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 q67) :); have q69 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hnceil ((q10 (ieval q13 (ieval q17
                                                           (ieval q22 (ieval q26 (ieval q30 (ieval q34 i)))))) - q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 i)))))))) / q14 (ieval q17 (ieval q22 (ieval q26
                                                           (ieval q30 (ieval q34 i))))))) q51 (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q68) :); have q70 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) 1 q33 :);
                                                           have q71 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q69 q70) :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ q45 (fun i => meshCount (q4
                                                           (ieval q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 i)))))))) (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 i))))))) (q14 (ieval q17
                                                           (ieval q22 (ieval q26 (ieval q30 (ieval q34 i))))))) q71 :); have q74 := (fun (q73 : Obj.El q33.obj) => q27 (ieval q30 (ieval q34 q73)) :);
                                                           have q75 := (@Plot.app _ _ _ _ _ _ _ _ q72 q74 (@plot_proof q33 _ q74) :); have q77 := (fun (q76 : Obj.El q33.obj) => q31 (ieval q34 q76) :);
                                                           have q78 := (@Plot.app _ _ _ _ _ _ _ _ q75 q77 (@plot_proof q33 _ q77) :);
                                                           have q180 : (∀ (q79 : Obj.El q33.obj), Scale.Mod G (hnatCast (meshCount (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q79)))))))) (q10 (ieval q13
                                                             (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q79))))))) (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q30 (ieval q34 q79))))))))) := (fun (q79 : Obj.El q33.obj) =>
                                                           let q81 := (ieval q26 (ieval q30 (ieval q34 q79)) :); let q82 := (ieval q17 (ieval q22 q81) :); let q83 := (ieval q13 q82 :); let q84 := (q4 (ieval q9 q83) :);
                                                           let q85 := (q10 q83 :); let q86 := (q14 q82 :); let q87 : (Hy ℝ) := hnatCast (meshCount q84 q85 q86); let q91 := (Tropic.Op.inv q90 q86 :); have q93 := (fun
                                                           (q88 : Tropic.Good q90 false false q91) => @Iff.mp (0 < q86) (¬Tropic.Good q90 true true q86) (Tropic.Op.ltNot q90 (Tropic.Step.zero q90) q86) (q23 q81) (@Iff.mp _ _
                                                           (@Tropic.Step.inv_good q90 q86 q91 rfl _ _) (@Tropic.Step.of_zero q90 q91 _ q88)) :); have q95 := (Tropic.Step.cmp_link q90 (Scale.v G) q91 q94 (q35 q79) q93 :);
                                                           let q102 := (q85 - q84 :); let q103 := (q102 / q86 :); let q104 := (q103 + 1 :); let q105 := (Tropic.Op.sub q90 q87 q104 :);
                                                           let q106 : (Tropic.Basis q90) := { base := 15, env := Tropic.fork q90 4 (Tropic.fork q90 1 (Tropic.fork q90 0 q100 fun h => q87) (Tropic.fork q90 2 q101 (Tropic.fork q90 3 (fun h =>
                                                                                                q103) fun h => q104))) (Tropic.fork q90 6 (Tropic.fork q90 5 (fun h => q105) fun h => q102) (Tropic.fork q90 7 (fun h => q91) (Tropic.fork q90 8
                                                           (fun h => q85) fun h => q84))) }; have q107 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q90 q106 5 q105 15 rfl rfl) _ _ (Tropic.spot_intro q90 q106 4 q104 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q90 q106 1 q87 15 rfl rfl) (Tropic.Op.subRow q90 q87 q104) :); have q109 := (Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q90 q106 2 q99 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) _ _ q108 :); have q110 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q90 _ _ _ (@Tropic.spot_intro q90 _ 3 _ 15 rfl rfl) q94 _
                                                           (@Tropic.spot_intro q90 _ 0 q94 15 rfl rfl) _ _ (@Tropic.spot_intro q90 _ 4 _ 15 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q107 _ q109) :); have q112 := (Tropic.Mag.ofOne _ _ _
                                                           (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) :); have q113 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q112) :);
                                                           have q117 := (Tropic.Lin.ofZero _ _ true q102 _ (@Tropic.Lin.rzNeg q90 q106 _ (@Tropic.Lin.radd q90 q106 q102 _ (Tropic.spot_intro q90 q106 6 q102 15 rfl rfl) q84 _
                                                           (Tropic.spot_intro q90 q106 9 q84 15 rfl rfl) q85 _ (@Tropic.spot_intro q90 q106 8 q85 15 rfl rfl) (@Tropic.Op.subRow q90 q85 q84))) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q90 q106 7 q91 15 rfl rfl) _ _ (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) (q35 q79) q93 (Tropic.Mag.rootMark q90 (Scale.v G)) :); have q137 := (fun
                                                           (q135 : ¬Tropic.Good q90 true false q91) => @Iff.mp (0 < q86) (¬Tropic.Good q90 true true q86) (Tropic.Op.ltNot q90 (Tropic.Step.zero q90) q86) (q23 q81) (@Iff.mp _ _
                                                           (@Tropic.Step.inv_good q90 q86 q91 rfl _ _) (@Tropic.Step.sign_cover q90 q91 q135)) :); have q150 := (And.right (meshCount_spec (q18 (ieval q22 q81)) (q23 q81)) :);
                                                           have q151 := (@Iff.mp _ (Tropic.Good q90 true true q105) (Tropic.Op.leSub q90 q87 q104) (And.left q150) :); have q152 := (Tropic.Lin.ofGood _ _ _ q87 _ _ _
                                                           (Tropic.spot_intro q90 q106 5 q105 15 rfl rfl) q151 :); have q157 := (Tropic.Step.inv_good q90 q87 (Tropic.Op.inv q90 q87) rfl false false :);
                                                           have q158 := (Tropic.Step.inv_good q90 q87 (Tropic.Op.inv q90 q87) rfl true false :); have q159 := (Iff.mpr q158 (trop_hnatCast (meshCount q84 q85 q86)) :);
                                                           have q170 := (Tropic.checked q90 q106 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2)
                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.swap (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2))) 15 rfl rfl :); have q172 := (fun (q167 : ¬Tropic.Cmp q90 q97 q99 q94) =>
                                                           have q168 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) q167 :); have q169 := (Tropic.Lin.plus _ _ _ _ _
                                                           (@Tropic.Lin.ofZero q90 q106 _ q99 _ (@Tropic.Lin.rzNeg q90 q106 _ q109)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q168 :); (Tropic.Lin.finish _ _ _ _ true _
                                                           (Tropic.spot_intro q90 q106 2 q99 15 rfl rfl) _ q169 1 q170 (Tropic.Op.scalePos _ _ _ _ q108) :) :); have q176 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q90 q106 2 q99 15 rfl rfl) _ _ (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) (Classical.byContradiction q172) q175 (Tropic.Mag.twoMark q90 (Scale.v G)) :);
                                                           have q177 := (Tropic.checked q90 q106 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl :); have q179 := (fun (q80 : ¬Scale.Mod G q87) => have q147 := (fun (q111 : Tropic.Promo q90 true q87 q103) =>
                                                           have q114 := (Tropic.Step.cmp_link _ q97 _ _ (Tropic.Step.promo_cmp _ _ _ _ q111) (Tropic.Step.cmp_z q90 (Scale.v G) q87 q94 q80) :); have q115 := (Tropic.Mag.ofMul _ _ _ _
                                                           (Tropic.spot_intro q90 q106 6 q102 15 rfl rfl) _ _ (Tropic.spot_intro q90 q106 7 q91 15 rfl rfl) _ _ (Tropic.spot_intro q90 q106 3 q103 15 rfl rfl)
                                                           (Tropic.Op.divRow q90 q102 q86) q114 :); have q122 := (fun (q119 : Tropic.Good q90 false false q102) => have q120 := (Tropic.Step.prod_left q90 q102 q91 q103
                                                           (Tropic.Op.divRow q90 q102 q86) q119 :); (Tropic.Step.cmp_link _ q97 _ _ (Tropic.Step.promo_cmp _ _ _ _ q111) (Tropic.Step.cmp_z q90 (Scale.v G) q87 q94 q80) q120 :) :);
                                                           have q125 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q115 :); have q130 := (fun (q118 : Tropic.Promo q90 true q102 q85) => have q123 := (Tropic.Step.cmp_link _ q97 _ _
                                                           (Tropic.Step.promo_cmp _ _ _ _ q118) q122 :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q90 q106 8 q85 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) (q31 (ieval q34 q79)) q123 (Tropic.Mag.rootMark q90 (Scale.v G)) :); have q126 := (Tropic.Mag.plus _ _ _ _ q113 _
                                                           (Tropic.Mag.plus _ _ _ _ q125 _ q124) :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.plus q90 q106 _ _ (@Tropic.Mag.weak q90 q106 _ q97 q87 _
                                                           (Tropic.spot_intro q90 q106 1 q87 15 rfl rfl) q103 _ (Tropic.spot_intro q90 q106 3 q103 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q111) (Tropic.Step.cmp_z q90
                                                           (Scale.v G) q87 q94 q80) (@Tropic.Mag.twoMark q90 _)) _ (@Tropic.Mag.weak q90 q106 _ q97 q102 _ (Tropic.spot_intro q90 q106 6 q102 15 rfl rfl) q85 _
                                                           (Tropic.spot_intro q90 q106 8 q85 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q118) q122 (@Tropic.Mag.twoMark q90 _))) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) _ _ (Tropic.spot_intro q90 q106 1 q87 15 rfl rfl) q80 q95 _ (Tropic.Mag.plus _ _ _ _ q126 _ q128)
                                                           (@Tropic.checked q90 q106 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q129 :) :); have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q90 q106 8 q85 15 rfl rfl) q130 :);
                                                           have q139 := (fun (q134 : Tropic.Good q90 true true q102) => have q138 := (Tropic.Step.prod_sign q90 q102 q91 q103 (Tropic.Op.divRow q90 q102 q86) true false q134
                                                           (Classical.byContradiction q137) :); (Tropic.Step.promo_sign _ _ _ _ q111 q138 :) :); have q141 := (fun (q116 : ¬Tropic.Promo q90 false q102 q84) =>
                                                           have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q90 q106 9 q84 15 rfl rfl) q116 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 15 8))) q131 (Tropic.Pack.spot (Nat.pow 15 9)) q132 :); (Tropic.Lin.finish q90 q106 true q102 true (Tropic.Pack.spot (Nat.pow 15 6))
                                                           (Tropic.spot_intro q90 q106 6 q102 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                                           (Nat.pow 15 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.spot (Nat.pow 15 9))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q117 _ q133) 0 (@Tropic.checked q90 q106 _ 15 rfl rfl) q139 :) :); have q142 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141) :);
                                                           have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q90 q106 9 q84 15 rfl rfl) _ _ (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) (q27 (ieval q30 (ieval q34 q79)))
                                                           (Tropic.Step.cmp_link _ q97 _ _ q142 q122) (Tropic.Mag.rootMark q90 (Scale.v G)) :); have q144 := (Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.plus _ _ _ _ q125 _ q143) :);
                                                           have q145 := (Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.plus q90 q106 _ _ (@Tropic.Mag.weak q90 q106 _ q97 q87 _ (Tropic.spot_intro q90 q106 1 q87 15 rfl rfl) q103 _
                                                           (Tropic.spot_intro q90 q106 3 q103 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q111) (Tropic.Step.cmp_z q90 (Scale.v G) q87 q94 q80) (@Tropic.Mag.twoMark q90 _)) _
                                                           (@Tropic.Mag.weak q90 q106 _ q97 q102 _ (Tropic.spot_intro q90 q106 6 q102 15 rfl rfl) q84 _ (Tropic.spot_intro q90 q106 9 q84 15 rfl rfl) q142 q122
                                                           (@Tropic.Mag.twoMark q90 _))) :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q90 q106 1 q87 15 rfl rfl) q80 q95 _ (Tropic.Mag.plus _ _ _ _ q144 _ q145) (@Tropic.checked q90 q106 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q146 :) :);
                                                           have q148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q90 q106 3 q103 15 rfl rfl) q147 :); have q149 := (Tropic.Lin.plus _ _ _ _ _
                                                           (Tropic.Lin.ofZero _ _ true q87 _ q110) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q148 :); have q163 := (fun (q156 : Tropic.Good q90 true true q87) =>
                                                           have q160 := (Iff.mpr (@Tropic.Step.inv_good q90 q87 _ rfl _ _) q156 :); have q161 := (Iff.mp q157 (Tropic.Step.sign_zero _ _ q159 q160) :); (Tropic.Step.cmp_z q90
                                                           (Scale.v G) q87 q94 q80 q161 :) :); have q165 := (fun (q96 : ¬Tropic.Cmp q90 q97 q87 q99) => have q153 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q90 q106 2 q99 15 rfl rfl) q96 :); have q154 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q153 2 :);
                                                           have q155 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q152 _ q154 :); (Tropic.Lin.finish q90 q106 true q87 true (Tropic.Pack.spot
                                                           (Nat.pow 15 1)) (@Tropic.spot_intro q90 _ 1 q87 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2)
                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) 2))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q155) 0
                                                           (@Tropic.checked q90 q106 _ 15 rfl rfl) q163 :) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q90 q106 1 q87 15 rfl rfl) _ _
                                                           (Tropic.spot_intro q90 q106 2 q99 15 rfl rfl) (Classical.byContradiction q165) (Tropic.Step.cmp_z q90 (Scale.v G) q87 q94 q80) (Tropic.Mag.twoMark q90 (Scale.v G)) :);
                                                           have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q90 q106 0 q94 15 rfl rfl) _ _ (Tropic.spot_intro q90 q106 1 q87 15 rfl rfl) q80 q95 _
                                                           (Tropic.Mag.plus _ _ _ _ q166 _ q176) q177 :); (Tropic.Mag.finish _ _ q178 :) :); (Classical.byContradiction q179 :) :); (@Plot.app _ _ _ _ _ _ _ _ q78 q180
                                                           (@plot_proof q33 _ q180) :) :); (@plot_fun q29 (fun i => Scale.Mod G (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q30 i)))))⁻¹) (fun i x => Grain G) q20 q7 (fun i =>
                                                           instLawTrivialSpaceUnit (Scale.Mod G (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q30 i)))))⁻¹)) (fun i x => instLawInternalSpaceDyn) (fun i md => uniform G (q4 (ieval q9 (ieval q13
                                                           (ieval q17 (ieval q22 (ieval q26 (ieval q30 i))))))) (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 i)))))) (meshCount (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22
                                                           (ieval q26 (ieval q30 i))))))) (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 i)))))) (q14 (ieval q17 (ieval q22 (ieval q26 (ieval q30 i)))))) (q27 (ieval q30 i))
                                                           (q31 i) (q271 (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 i))))))) (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 (ieval q30 i)))))) (q14 (ieval q17
                                                           (ieval q22 (ieval q26 (ieval q30 i))))) (q18 (ieval q22 (ieval q26 (ieval q30 i)))) (q23 (ieval q26 (ieval q30 i))) (q27 (ieval q30 i)) (q31 i) md)) q182 :) :); (@plot_fun q25
                                                           (fun i => Scale.Mod G (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i)))))) (fun i x => Scale.Mod G (q14 (ieval q17 (ieval q22 (ieval q26 i))))⁻¹ → Grain G) q20
                                                           (Space.hom q20 q7) (fun i => instLawTrivialSpaceUnit (Scale.Mod G (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))))) (fun i x => instLawForallHom) (fun i mb md => uniform G
                                                           (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i)))))) (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))) (meshCount (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22
                                                           (ieval q26 i)))))) (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))) (q14 (ieval q17 (ieval q22 (ieval q26 i))))) (q27 i) mb (q271 (q4 (ieval q9 (ieval q13 (ieval q17
                                                           (ieval q22 (ieval q26 i)))))) (q10 (ieval q13 (ieval q17 (ieval q22 (ieval q26 i))))) (q14 (ieval q17 (ieval q22 (ieval q26 i)))) (q18 (ieval q22 (ieval q26 i))) (q23 (ieval q26 i))
                                                           (q27 i) mb md)) q273 :) :); (@plot_fun q21 (fun i => Scale.Mod G (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 i)))))) (fun i x => Scale.Mod G (q10 (ieval q13 (ieval q17
                                                           (ieval q22 i)))) → Scale.Mod G (q14 (ieval q17 (ieval q22 i)))⁻¹ → Grain G) q20 q276 (fun i => instLawTrivialSpaceUnit (Scale.Mod G (q4 (ieval q9 (ieval q13 (ieval q17
                                                           (ieval q22 i))))))) (fun i x => instLawForallHom) (fun i ma mb md => uniform G (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 i))))) (q10 (ieval q13 (ieval q17 (ieval q22 i))))
                                                           (meshCount (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q22 i))))) (q10 (ieval q13 (ieval q17 (ieval q22 i)))) (q14 (ieval q17 (ieval q22 i)))) ma mb (q271 (q4 (ieval q9 (ieval q13
                                                           (ieval q17 (ieval q22 i))))) (q10 (ieval q13 (ieval q17 (ieval q22 i)))) (q14 (ieval q17 (ieval q22 i))) (q18 (ieval q22 i)) (q23 i) ma mb md)) q275 :) :); (@plot_fun q16 (fun i =>
                                                           0 < q14 (ieval q17 i)) (fun i x => Scale.Mod G (q4 (ieval q9 (ieval q13 (ieval q17 i)))) → Scale.Mod G (q10 (ieval q13 (ieval q17 i))) → Scale.Mod G (q14
                                                           (ieval q17 i))⁻¹ → Grain G) q20 q279 (fun i => instLawTrivialSpaceUnit (0 < q14 (ieval q17 i))) (fun i x => instLawForallHom) (fun i p ma mb md => uniform G (q4 (ieval q9 (ieval q13
                                                           (ieval q17 i)))) (q10 (ieval q13 (ieval q17 i))) (meshCount (q4 (ieval q9 (ieval q13 (ieval q17 i)))) (q10 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i))) ma mb (q271 (q4 (ieval q9
                                                           (ieval q13 (ieval q17 i)))) (q10 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) (q18 i) p ma mb md)) q278 :) :); (@plot_fun q12 (fun i => q4 (ieval q9 (ieval q13 i)) ≤ q10
                                                           (ieval q13 i)) (fun i x => 0 < q14 i → Scale.Mod G (q4 (ieval q9 (ieval q13 i))) → Scale.Mod G (q10 (ieval q13 i)) → Scale.Mod G (q14 i)⁻¹ → Grain G) q20 q282 (fun i =>
                                                           instLawTrivialSpaceUnit (q4 (ieval q9 (ieval q13 i)) ≤ q10 (ieval q13 i))) (fun i x => instLawForallHom) (fun i ab p ma mb md => uniform G (q4 (ieval q9 (ieval q13 i))) (q10
                                                           (ieval q13 i)) (meshCount (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i)) (q14 i)) ma mb (q271 (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i))
                                                           (q14 i) ab p ma mb md)) q281 :) :); (@plot_fun q8 (fun i => Obj.El q5) (fun i x => q4 (ieval q9 i) ≤ q10 i → 0 < x → Scale.Mod G (q4 (ieval q9 i)) → Scale.Mod G
                                                           (q10 i) → Scale.Mod G x⁻¹ → Grain G) q7 q285 (fun i => instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i d ab p ma mb md => uniform G (q4 (ieval q9 i)) (q10 i)
                                                           (meshCount (q4 (ieval q9 i)) (q10 i) d) ma mb (q271 (q4 (ieval q9 i)) (q10 i) d ab p ma mb md)) q284 :) :); (@plot_fun q2 (fun i => Obj.El q5) (fun i x =>
                                                           (d : Obj.El q5) → q4 i ≤ x → 0 < d → Scale.Mod G (q4 i) → Scale.Mod G x → Scale.Mod G d⁻¹ → Grain G) q7 q288 (fun i => instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom)
                                                           (fun i b d ab p ma mb md => uniform G (q4 i) b (meshCount (q4 i) b d) ma mb (q271 (q4 i) b d ab p ma mb md)) q287 :) :);
                                                           (@plot_fun q1 (fun i => Obj.El q5) (fun i x => (b d : Obj.El q5) → x ≤ b → 0 < d → Scale.Mod G x → Scale.Mod G b → Scale.Mod G d⁻¹ → Grain G) q7 (Space.hom q7 q288) (fun i =>
                                                              instLawElInternalSpaceDyn q5) (fun i x => instLawForallHom) (fun i a b d ab p ma mb md => uniform G a b (meshCount a b d) ma mb (q271 a b d ab p ma mb md)) q290 :))

theorem mesh_spec {b d ab p ma mb md} :
    (mesh G a b d ab p ma mb md).HasMesh a b (min (b-a) (d/2)) d := by
  set s := mesh G a b d ab p ma mb md
  obtain ⟨pos,_,l,r⟩ := meshCount_spec ab p
  have h : s.HasMesh a b ((b-a)/meshCount a b d) ((b-a)/meshCount a b d) := by
    unfold s mesh; exact uniform_mesh ab pos
  exact ⟨h.lo,h.hi, fun i => l.trans (h.lower i),p.le,fun i => (h.upper i).trans r⟩

theorem mesh_card {b d ab p ma mb md} :
    ((mesh G a b d ab p ma mb md).card : ℝˢ) ≤ (b-a)/d + 2 :=
  by
    unfold mesh uniform
    refine line_card.trans ?_
    linarith [(meshCount_spec ab p).2.1]

theorem exists_fine (G : Scale) (a b d : ℝˢ) (ab : a ≤ b) (p : 0 < d)
    (ma : G.Mod a) (mb : G.Mod b)
    (md : G.Mod d⁻¹) :
    ∃ s : Grain G, s.lo = a ∧ s.hi = b ∧ s.Fine d :=
  ⟨mesh G a b d ab p ma mb md,mesh_spec.lo,mesh_spec.hi,mesh_spec.fine⟩

end OAI.NumberTheory.RankCircuits.NSA.Grain
