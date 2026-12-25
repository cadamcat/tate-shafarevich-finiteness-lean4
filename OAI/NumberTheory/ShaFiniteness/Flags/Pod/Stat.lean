-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Quote

/-!
# A positive functional from the raw apartment

Unnormalized lane-wise moments, on pairs of scores. We use a relation instead
of defining an expectation on an explicit space of functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


open Set

abbrev Test := ℝ × ℝ → ℝ
def rect (a b : ℝ) : Set (ℝ × ℝ) := Ici a ×ˢ Iio b
def callSq (z a : ℝ) : ℝ := max (z + a) 0 ^ 2

lemma callSq_nonneg (z a) : 0 ≤ callSq z a := sq_nonneg _

def ex (f : Test) (x y : ℝˢ) : ℝˢ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => f ((delta% (delta% ρ.1).2), (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty x) y) (fixed ℝ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 y q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q4 q6 q5 :);
                                            have q8 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => f (ρ.1.2, ρ.2)) _ (fixed ℝ) _ q7 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                            (@Transfer.tr_std q1 Type ℝ) q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q11 :)
                                          exact Transfer.doneClose _ _ q13))

open HX.Obj Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
  {c : Book V}
variable {L : Type*} [RankLat L] {ρ : GateAction L} {S : CompleteSublattice L}
  (P : Panels c ρ S)

variable {X Y : V.Flag}

def Stat (X Y : V.Flag) (f : Test) (r : G.R) : Prop :=
  ∀ (F : V.Frame) (x : F.Code X) (y : F.Code Y),
    ∃ g : F.index → G.R,
      Legal g ∧ (∀ i, ex f (x.val i) (y.val i) =ₐ[G.v] (g i).val) ∧
      r = Scale.sum fun i => g i * F.mass i

namespace Stat

variable {f g : Test} {r s : G.R}

lemma mono (hf : Stat X Y f r) (hg : Stat X Y g s) (h : f ≤ g) : r ≤ s := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  obtain ⟨a,la,ea,rfl⟩ := hf F x y
  obtain ⟨b,lb,eb,rfl⟩ := hg F x y
  refine Scale.sum_mono (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (la J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›))
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (lb J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›)) fun i =>
    mul_le_mul_of_nonneg_right ?_ (F.mass_nonneg _)
  have : ex f (x.val i) (y.val i) ≤ ex g (x.val i) (y.val i) := by
    (suffices q0 : ∀ (capture capture_1 : ℝ), f (capture, capture_1) ≤ g (capture, capture_1) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q18 := fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6 (x.val i) q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x.val i) _ q7
          (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q6 (y.val i) q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (y.val i) _ q9 q11 q10 :);
          have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => f (ρ.1.2, ρ.2)) _ (fixed ℝ) _ q12 (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q6 Type ℝ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q16 :)
        have q33 := fun (q21 : ShelfModel.Stage) => have q31 := (fun (q22 : ShelfModel.Sample → ℝ) (q23 : Rep q21 (x.val i) q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x.val i) _ q22
          (@Transfer.Prog.models_empty q21) q23 :); have q29 := (fun (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q21 (y.val i) q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (y.val i) _ q24 q26 q25 :);
          have q28 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => g (ρ.1.2, ρ.2)) _ (fixed ℝ) _ q27 (@Transfer.tr_std q21 Type ℝ) :); (Transfer.doneBase q21 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q21 Type ℝ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℝ) q31 :)
        have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 (x.val i) q2) => have q40 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 (y.val i) q4) =>
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ex f (x.val i) (y.val i)) _ (fun i => f (q2 i, q4 i)) (@Transfer.Prog.models_empty q1) q19 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ q4 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) q5) :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ (ex g (x.val i) (y.val i)) _ (fun i => g (q2 i, q4 i)) q20 q34 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 (q2 q37) (q4 q37) :);
          (Transfer.doneBase q1 _ (Transfer.finish _ _ q36 q38) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q42 :)
        exact Transfer.doneClose _ _ q44); intro capture capture); exact h _
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Tropic.Step.one q3
   let q5 := ex g (x.val i) (y.val i)
   let q6 := Scale.R.val (b i)
   let q7 := q5 - q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 q7) (@Iff.refl _) (eb i)
   let q10 := Scale.R.val (a i)
   let q11 := Tropic.Op.sub q3 q10 q6
   let q12 := ex f (x.val i) (y.val i)
   let q13 := q12 - q10
   let q14 := Tropic.Op.sub q3 q12 q5
   let q15 : (Tropic.Basis q3) := { base := 17, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => q11) fun h => q6)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q10)
     fun h => q13) (Tropic.fork q3 6 (fun h => q12) (Tropic.fork q3 7 (fun h => q5) fun h => q14))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q15 2 q11 17 rfl rfl) _ _ (Tropic.spot_intro q3 q15 3 q6 17 rfl rfl) _ _ (Tropic.spot_intro q3 q15 4 q10 17 rfl rfl) (Tropic.Op.subRow q3 q10 q6)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q15 5 q13 17 rfl rfl) _ _ (Tropic.spot_intro q3 q15 4 q10 17 rfl rfl) _ _ (Tropic.spot_intro q3 q15 6 q12 17 rfl rfl) (Tropic.Op.subRow q3 q12 q10)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzPlus q3 q15 _ (@Tropic.Lin.radd q3 q15 q7 _ (@Tropic.spot_intro q3 q15 0 q7 17 rfl rfl) q6 _ (Tropic.spot_intro q3 q15 3 q6 17 rfl rfl) q5 _
     (@Tropic.spot_intro q3 q15 7 q5 17 rfl rfl) (@Tropic.Op.subRow q3 q5 q6)) _ (@Tropic.Lin.radd q3 q15 q14 _ (@Tropic.spot_intro q3 q15 8 q14 17 rfl rfl) q5 _ (@Tropic.spot_intro q3 q15 7 q5 17 rfl rfl) q12 _
     (Tropic.spot_intro q3 q15 6 q12 17 rfl rfl) (@Tropic.Op.subRow q3 q12 q5)))
   have q21 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 q13) (@Iff.refl _) (ea i)
   let q25 := Tropic.Step.two q3
   have q42 := @Iff.mp _ (Tropic.Good q3 true true q14) (Tropic.Op.leSub q3 q12 q5) this
   have q43 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q3 q15 8 q14 17 rfl rfl) q42
   have q52 := Tropic.checked q3 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) 17 rfl rfl
   have q54 := fun (q1 : ¬a i ≤ b i) => have q24 := (fun (q22 : Tropic.Good q3 false false q11) => have q23 := (@Iff.mpr _ (Tropic.Good q3 true true q11) (Tropic.Op.leSub q3 q10 q6) (Tropic.Step.of_zero _ _ true q22) :); (q1 (Iff.mpr
     (@RTrop.le G (a i) (b i)) q23) :) :); have q31 := (fun (q28 : q10 = q6) => have q29 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q10 q6) q28) :); have q30 := (@Iff.mpr _ (Tropic.Good q3 true true q11)
     (Tropic.Op.leSub q3 q10 q6) q29 :); (q1 (Iff.mpr (@RTrop.le G (a i) (b i)) q30) :) :); have q32 := (Tropic.Op.impApp _ _ (@Scale.R.gap G (a i) (b i)) (Iff.mpr (Iff.refl (¬q10 = q6)) q31) :); have q34 := (fun (q27 : ¬Tropic.Cmp q3
     (Scale.v G) q4 q11) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q10 - q6)) (Iff.refl (¬Scale.Tiny G (q10 - q6))) q32 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q15 1 q4 17 rfl rfl) _ _
     (Tropic.spot_intro q3 q15 2 q11 17 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rootMark q3 (Scale.v G)) :); have q38 := (fun (q20 : Tropic.Promo q3 false q11 q13) =>
     have q26 := (Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.promo_cmp _ _ _ _ q20) q24 :); have q36 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q3 q15 2 q11 17 rfl rfl) _ _ (Tropic.spot_intro q3 q15 5 q13 17 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q20) q24 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 5 q13 17 rfl rfl) _ _ (Tropic.spot_intro q3 q15 1 q4 17 rfl rfl) q21 q26 _
     (Tropic.Mag.plus _ _ _ _ q35 _ q36) (@Tropic.checked q3 q15 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Lin.ofNotPromo q3 q15 q11 false q13 (Tropic.Pack.spot (Nat.pow 17 5))
     (Tropic.spot_intro q3 q15 5 q13 17 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q19) (Tropic.Pack.spot (Nat.pow 17 5)) q39 :); have q47 := (fun (q45 : Tropic.Good q3 true true q11) =>
     have q46 := (Iff.mpr (@RTrop.le G (a i) (b i)) (@Iff.mpr _ _ (Tropic.Op.leSub q3 q10 q6) q45) :); (q1 q46 :) :); have q49 := (fun (q9 : ¬Tropic.Promo q3 true q11 q7) => have q41 := (Tropic.Lin.ofNotPromo q3 q15 q11 true q7
     (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q3 q15 0 q7 17 rfl rfl) q9 :); have q44 := (Tropic.Lin.plus q3 q15 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q41 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 8))) q43 :); (Tropic.Lin.finish q3 q15 true q11 true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro q3 _ 2 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.spot
     (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q44) 0 (@Tropic.checked q3 q15 _ 17 rfl rfl) q47 :) :);
     have q50 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49) :); have q51 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q3 q15 2 q11 17 rfl rfl) _ _ (Tropic.spot_intro q3 q15 0 q7 17 rfl rfl) q50 q24
     (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q15 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q3 q15 1 q4 17 rfl rfl) q8 (Tropic.Step.cmp_link _ q25 _ _ q50 q24) _
     (Tropic.Mag.plus _ _ _ _ q35 _ q51) q52 :); (Tropic.Mag.finish _ _ q53 :)
   exact Classical.byContradiction q54)

lemma add (hf : Stat X Y f r) (hg : Stat X Y g s) :
    Stat X Y (f+g) (r+s) := by
  intro F x y
  obtain ⟨a,la,ea,rfl⟩ := hf F x y
  obtain ⟨b,lb,eb,rfl⟩ := hg F x y
  refine ⟨fun i => a i + b i, by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (la J) ‹Plot x›)) (Plot.app (lb J) ‹Plot x›), fun i => ?_, ?_⟩
  · have e (u v) : ex (f+g) u v = ex f u v + ex g u v := by (suffices q0 : ∀ (u v : ℝ), (f + g) (u, v) = f (u, v) + g (u, v) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q4 := fixed ℝ
                                                                have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7 u q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q8
                                                                  (@Transfer.Prog.models_empty q7) q9 :); have q15 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7 v q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ℝ) q4 _ v _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (f + g) (ρ.1.2, ρ.2)) _ q4 _ q13 (@Transfer.tr_std q7 Type ℝ) :);
                                                                  (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q15 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q17 :)
                                                                have q23 := @instAddHy._proof_1 ℝ Real.instAdd (ex f u v) (ex g u v)
                                                                have q36 := fun (q24 : ShelfModel.Stage) => have q34 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q24 u q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ℝ) q4 _ u _ q25 (@Transfer.Prog.models_empty q24) q26 :); have q32 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q24 v q27) => have q30 := (Transfer.Prog.models_push _
                                                                  (fun ρ => ℝ) q4 _ v _ q27 q29 q28 :); have q31 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => f (ρ.1.2, ρ.2)) _ q4 _ q30 (@Transfer.tr_std q24 Type ℝ) :);
                                                                  (Transfer.doneBase q24 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℝ) q32 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℝ) q34 :)
                                                                have q51 := fun (q39 : ShelfModel.Stage) => have q49 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q39 u q40) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ℝ) q4 _ u _ q40 (@Transfer.Prog.models_empty q39) q41 :); have q47 := (fun (q42 : ShelfModel.Sample → ℝ) (q43 : Rep q39 v q42) => have q45 := (Transfer.Prog.models_push _
                                                                  (fun ρ => ℝ) q4 _ v _ q42 q44 q43 :); have q46 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => g (ρ.1.2, ρ.2)) _ q4 _ q45 (@Transfer.tr_std q39 Type ℝ) :);
                                                                  (Transfer.doneBase q39 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q47 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q49 :)
                                                                have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 u q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q2
                                                                  (@Transfer.Prog.models_empty q1) q3 :); have q58 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 v q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  ℝ) q4 _ v _ q5 q20 q6 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q21 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (Transfer.doneClose _ _ q36) _ q21 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ex f u v) _ (fun i => f (q2 i, q5 i))
                                                                  (@Transfer.Prog.models_empty q1) q37 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q21 :); have q53 := (Transfer.Prog.models_push _
                                                                  (fun ρ => ℝ) q4 _ (ex g u v) _ (fun i => g (q2 i, q5 i)) q38 q52 :); have q54 := (Transfer.tr_eq _ _ (ex (f + g) u v) _ _ _ q22
                                                                  (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q53) :); have q56 := (fun (q55 : ShelfModel.Sample) => q0 (q2 q55) (q5 q55) :); (Transfer.doneBase q1 _
                                                                  (Transfer.finish _ _ q54 q56) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q58 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q60 :)
                                                                exact Transfer.doneClose _ _ q62); clear u v; intro u v); rfl
    rw [e]; (set_option backward.isDefEq.respectTransparency false in
             let q2 := ex f (x.val i) (y.val i)
             let q3 := ex g (x.val i) (y.val i)
             let q4 := q2 + q3
             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
             let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
             let q7 := Tropic.Step.one q6
             let q8 := q3 - Scale.R.val (b i)
             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q8) (@Iff.refl _) (eb i)
             let q11 := Tropic.Step.two q6
             let q12 := q4 - Scale.R.val (a i + b i)
             let q13 := q2 - Scale.R.val (a i)
             let q14 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q7) (Tropic.fork q6 2 (fun h => q12) (Tropic.fork q6 3 (fun h => q2) fun h => q3)))
                                                (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q4) fun h => Scale.R.val (a i)) (Tropic.fork q6 7 (fun h => Scale.R.val (b i)) (Tropic.fork q6 8 (fun h => Scale.R.val (a i) + Scale.R.val (b i))
               fun h => q13))) }
             have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 3 q2 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q3 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 5 q4 19 rfl rfl) (@Eq.refl (Hy ℝ) q4)
             have q16 := Tropic.spot_intro q6 q14 6 (Scale.R.val (a i)) 19 rfl rfl
             have q17 := Tropic.spot_intro q6 q14 7 (Scale.R.val (b i)) 19 rfl rfl
             have q18 := Tropic.spot_intro q6 q14 8 (Scale.R.val (a i) + Scale.R.val (b i)) 19 rfl rfl
             have q19 := @Eq.refl (Hy ℝ) (Scale.R.val (a i) + Scale.R.val (b i))
             have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q19)
             have q21 := Tropic.Op.subRow q6 q4 (Scale.R.val (a i) + Scale.R.val (b i))
             have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 2 q12 19 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro q6 q14 5 q4 19 rfl rfl) q21
             have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q13 _ (@Tropic.spot_intro q6 q14 9 q13 19 rfl rfl) _ _ q16 q2 _ (Tropic.spot_intro q6 q14 3 q2 19 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _
               (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q8 _ (@Tropic.spot_intro q6 q14 0 q8 19 rfl rfl) _ _ q17 q3 _ (Tropic.spot_intro q6 q14 4 q3 19 rfl rfl) (@Tropic.Op.subRow q6 q3 _)))
             have q24 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
             have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q13) (@Iff.refl _) (ea i)
             have q32 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
             have q43 := fun (q1 : ¬AlmostEq (Scale.v G) q4 (Scale.R.val (a i + b i))) => have q28 := (fun (q27 : ¬Tropic.Cmp q6 (Scale.v G) q7 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
               (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q12 19 rfl rfl)
               (Classical.byContradiction q28) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q34 := (fun (q25 : Tropic.Cmp q6 q11 q12 q13) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _
               (Tropic.spot_intro q6 q14 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 9 q13 19 rfl rfl) q25 q29 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _
               (Tropic.spot_intro q6 q14 9 q13 19 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q7 19 rfl rfl) q26 (Tropic.Step.cmp_link _ _ _ _ q25 q29) _ (Tropic.Mag.plus _ _ _ _ q30 _ q31) q32 :); (Tropic.Mag.finish _ _ q33 :) :);
               have q35 := (Tropic.Lin.ofSmall q6 q14 false q12 false q13 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q6 q14 9 q13 19 rfl rfl) q34 :); have q40 := (fun (q10 : ¬Tropic.Cmp q6 q11 q12 q8) =>
               have q36 := (Tropic.Lin.ofSmall q6 q14 false q12 false q8 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q6 q14 0 q8 19 rfl rfl) q10 :); have q37 := (Tropic.Lin.plus q6 q14 false q12 (Tropic.Pack.spot
               (Nat.pow 19 9)) q35 (Tropic.Pack.spot (Nat.pow 19 0)) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q24) _ q37 :); (Tropic.Lin.finish q6 q14 false q12 false (Tropic.Pack.spot
               (Nat.pow 19 2)) (@Tropic.spot_intro q6 _ 2 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
               (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
               (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus
               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
               (Nat.pow 19 0)))) q38 0 (@Tropic.checked q6 q14 _ 19 rfl rfl) q29 :) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q29 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
               (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q9 q41 _ (@Tropic.Mag.plus q6 q14 _ _ q30 _ (@Tropic.Mag.weak q6 q14 _ q11 q12 _ (Tropic.spot_intro q6 q14 2 q12 19 rfl rfl) q8 _
               (Tropic.spot_intro q6 q14 0 q8 19 rfl rfl) (Classical.byContradiction q40) q29 (Tropic.Mag.twoMark q6 (Scale.v G)))) (@Tropic.checked q6 q14 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
             exact Classical.byContradiction q43)
  · simp_rw [add_mul]; rw [Scale.sum_add (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (la J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›))
      (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (lb J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›))]

lemma smul (t : ℝ) (hf : Stat X Y f r) : Stat X Y (t • f) (G.ofReal t * r) := by
  intro F x y
  obtain ⟨a,la,ea,rfl⟩ := hf F x y
  refine ⟨fun i => G.ofReal t * a i, by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (Scale.ofReal G t) J)) (Plot.app (la J) ‹Plot x›), fun i => ?_, ?_⟩
  · have e (u v) : ex (t • f) u v = std t * ex f u v := by (suffices q0 : ∀ (u v : ℝ), (t • f) (u, v) = t * f (u, v) from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               let q4 := fixed ℝ
                                                               have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7 u q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q8
                                                                 (@Transfer.Prog.models_empty q7) q9 :); have q15 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7 v q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 ℝ) q4 _ v _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (t • f) (ρ.1.2, ρ.2)) _ q4 _ q13 (@Transfer.tr_std q7 Type ℝ) :);
                                                                 (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q15 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q17 :)
                                                               have q23 := @instMulHy._proof_1 ℝ Real.instMul (std t) (ex f u v)
                                                               have q37 := fun (q25 : ShelfModel.Stage) => have q35 := (fun (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q25 u q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 ℝ) q4 _ u _ q26 (@Transfer.Prog.models_empty q25) q27 :); have q33 := (fun (q28 : ShelfModel.Sample → ℝ) (q29 : Rep q25 v q28) => have q31 := (Transfer.Prog.models_push _
                                                                 (fun ρ => ℝ) q4 _ v _ q28 q30 q29 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => f (ρ.1.2, ρ.2)) _ q4 _ q31 (@Transfer.tr_std q25 Type ℝ) :);
                                                                 (Transfer.doneBase q25 _ q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℝ) q33 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℝ) q35 :)
                                                               have q48 := fun (q1 : ShelfModel.Stage) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (std t) _ (fun i => t) (@Transfer.Prog.models_empty q1)
                                                                 (@Transfer.tr_std q1 ℝ t) :); have q46 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 u q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q2
                                                                 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 v q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 ℝ) q4 _ v _ q5 q20 q6 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q21 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                 (Transfer.doneClose _ _ q37) _ q21 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ex f u v) _ (fun i => f (q2 i, q5 i)) q24 q38 :);
                                                                 have q40 := (Transfer.tr_eq _ _ (ex (t • f) u v) _ _ _ q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q39) :); have q42 := (fun (q41 : ShelfModel.Sample) => q0 (q2 q41)
                                                                 (q5 q41) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q40 q42) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q44 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q46 :)
                                                               exact Transfer.doneClose _ _ q48); clear u v; intro u v); rfl
    rw [e]
    have e' : (G.ofReal t).val = std t := rfl
    rw [Scale.R.val_mul,e']; exact (ea i).mul_left (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                        let q4 := Tropic.Step.one q3
                                                        have q6 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q4) fun h => std t }) 0 q4 5 rfl rfl
                                                        have q7 := Tropic.spot_intro q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q4) fun h => std t }) 1 (std t) 5 rfl rfl
                                                        have q9 := Tropic.checked q3 ({ base := 5, env := Tropic.fork q3 0 (fun h => q4) fun h => std t }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                        have q11 := fun (q1 : ¬Grow (Scale.v G) (std t) 1) => have q5 := (Tropic.Step.cmp_link q3 (Tropic.Step.two q3) (std t) q4 (@And.left _ _ (@trop_std t)) (Tropic.Step.cmp_z q3
                                                          (Scale.v G) (std t) q4 q1) :); have q8 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q7 _ _ q6 (@And.left _ _ (@trop_std t)) (Tropic.Step.cmp_z q3 (Scale.v G) (std t) q4 q1)
                                                          (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q10 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q7 q1 q5 _ q8 q9 :); (Tropic.Mag.finish _ _ q10 :)
                                                        exact Classical.byContradiction q11))
  · simp_rw [mul_assoc]; rw [Scale.sum_mul _ (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (la J) ‹Plot x›)) (Plot.app (Frame.legal_mass F J) ‹Plot x›))]

open Classical in
lemma gap (a b) : Stat X Y ((rect a b).indicator 1) (rawGap (X.cut (std a)) (Y.cut (std b))) := by
  intro F x y
  refine ⟨fun i => if std a ≤ x.val i ∧ y.val i < std b then 1 else 0,
    by exact fun I => plot_fun fun J r x_1 a_1 => plot_ite (Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
         (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (std a)) J) (Plot.app (x.legal_val J) ‹Plot x_1›)))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 < ρ.2)
         (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (y.legal_val J) ‹Plot x_1›)) (legal_auto (std b) J)))) (legal_auto 1 J)
         (legal_auto 0 J), fun i => ?_, ?_⟩
  · have e (u v) : ex ((rect a b).indicator 1) u v =
        if std a ≤ u ∧ v < std b then 1 else 0 := by (suffices q0 : ∀ (x15 : ℝ), ∀ (x16 : ℝ), @Eq ℝ (Set.indicator (rect a b) 1 (x15, x16)) (@ite ℝ (a ≤ x15 ∧ x16 < b) (propDecidable (a ≤ x15 ∧ x16 < b)) 1 0) from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q4 := fixed ℝ
                                                         have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7 u q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q8
                                                           (@Transfer.Prog.models_empty q7) q9 :); have q15 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7 v q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           ℝ) q4 _ v _ q10 q12 q11 :); have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Set.indicator (rect a b) 1 (ρ.1.2, ρ.2)) _ q4 _ q13 (@Transfer.tr_std q7 Type ℝ) :);
                                                           (Transfer.doneBase q7 _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q17 :)
                                                         have q23 := @ite_internal q4 (std a ≤ u ∧ v < std b) instDecidableAnd 1 0
                                                         have q24 := @icond._proof_1 q4 (truthData (std a ≤ u ∧ v < std b)) 1 0
                                                         have q45 := fun (q1 : ShelfModel.Stage) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1)
                                                           (@Transfer.tr_std q1 Type ℝ) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (std a) _ (fun i => a) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ a) :);
                                                           have q43 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 u q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                           have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q2 q26 q3 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q41 := (fun
                                                           (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 v q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ v _ q5 q20 q6 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (Transfer.doneClose _ _ q19) _ q21 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ v _ q5 (@Transfer.Prog.models_empty q1) q6 :);
                                                           have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (std b) _ (fun i => b) q29 (@Transfer.tr_std q1 ℝ b) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                           ρ.1.2 < ρ.2) _ _ q30 :); have q32 := (Transfer.rep_truthData _ _ (Transfer.tr_and _ _ _ _ q28 q31) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _
                                                           (truthData (std a ≤ u ∧ v < std b)) _ (fun i => a ≤ q2 i ∧ q5 i < b) q25 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ 1 _ (fun i => 1) q33
                                                           (@Transfer.tr_std q1 ℝ 1) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ 0 _ (fun i => 0) q34 (@Transfer.tr_std q1 ℝ 0) :);
                                                           have q36 := (Transfer.rep_rewrite _ _ _ q23 _ _ (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q35) :); have q37 := (Transfer.tr_eq _ _ (ex (Set.indicator
                                                           (rect a b) 1) u v) _ _ _ q22 q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 (q2 q38) (q5 q38) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q37 q39) :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q43 :)
                                                         exact Transfer.doneClose _ _ q45); clear u v; intro u v); simp [rect,Set.indicator]
    rw [e]; dsimp only; split <;> (first
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                      let q4 := Tropic.Step.one q3
                                      have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) (fun h => q4))) 0
                                        (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) 5 rfl rfl
                                      have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) (fun h =>
                                        q4))) 1 q4 5 rfl rfl
                                      have q7 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 (Tropic.Op.subRow q3 q4 q4)
                                      have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)) _ (Tropic.Lin.rzNeg _ _ _ q7)
                                      have q13 := fun (q11 : Tropic.Good q3 false false q4) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q11)
                                      have q16 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@Scale.R.val G 1))) => have q10 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q4 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El
                                        (fixed ℝ)) (Obj.El (fixed ℝ)) _ 1 (@Scale.R.val G 1)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q14 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q10) q13 :);
                                        (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q14 :)
                                      exact byContradiction q16)
                                   | (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                      have q4 := Tropic.Op.subRow q3 (Tropic.Step.zero q3) (Tropic.Step.zero q3)
                                      have q5 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) (fun h =>
                                        Tropic.Step.zero q3))) 0 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) 5 rfl rfl
                                      have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 5 (@Tropic.fork q3 0 (fun (h : ℕ) => @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) (fun h =>
                                        Tropic.Step.zero q3))) 1 (Tropic.Step.zero q3) 5 rfl rfl
                                      have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q6 q4)
                                      have q8 := Tropic.Lin.ofZero _ _ false (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)) _ q7
                                      let q10 := Tropic.Step.one q3
                                      have q14 := fun (q12 : Tropic.Good q3 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q12)
                                      have q17 := fun (q1 : @Not (@AlmostEq (Obj.El (fixed ℝ)) _ _ (Scale.v G) 0 (@Scale.R.val G 0))) => have q11 := (fun (q9 : @Not (@Tropic.Cmp q3 (Scale.v G) q10 (@HSub.hSub (Obj.El (fixed ℝ)) (Obj.El
                                        (fixed ℝ)) (Obj.El (fixed ℝ)) _ 0 (@Scale.R.val G 0)))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q15 := (Tropic.Step.cmp_link _ _ _ _ (byContradiction q11) q14 :);
                                        (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ q8 0 (@Tropic.checked q3 _ _ 5 rfl rfl) q15 :)
                                      exact byContradiction q17))
  · rw [rawGap, (x.marks _).dim, ((x.marks _).inf (y.marks _)).dim]
    (suffices q0 : ∀ (i : Obj.El F.index), ((if std a ≤ x.val i then Frame.mass F i else 0) - if std a ≤ x.val i ∧ std b ≤ y.val i then Frame.mass F i else 0) = (fun i =>
       if std a ≤ x.val i ∧ y.val i < std b then 1 else 0) i * Frame.mass F i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q3 := F.index
        have q5 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
        let q6 := Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (std a)
        have q11 := fun (q1 : NSA.Probe) (q2 : Obj.El q1.obj → Obj.El q3) (q4 : Plot q2) => have q7 := (Plot.app (@Frame.Code.legal_val G κ C V F X x q1) q4 :); have q8 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
          (@legal_auto _ _ _ q5 q6 q1) q7 :); have q9 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q8 :); (plot_ite q9 (Plot.app (@Frame.legal_mass G κ C V F q1) q4) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q1) :)
        let q12 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q13 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q12 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => if std a ≤ x.val i then Frame.mass F i else 0) q11
        have q14 := @Frame.small G κ C V F
        have q15 := @Scale.small_hFinite _ _ q14
        let q16 := @HMeasure.count q3 (@HFinset.univ q3 q15)
        have q17 := @testable_sub _ (@HFinset.pred q3 (@HFinset.univ q3 q15)) (@Scale.Small.testable _ _ q14)
        have q18 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q17
        have q19 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q14)
        have q20 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) Scale.sum (instSummatorRElReval q16) (fun i => if std a ≤ x.val i then Frame.mass F i else 0) q13
        have q31 := fun (q21 : NSA.Probe) (q22 : Obj.El q21.obj → Obj.El q3) (q23 : Plot q22) => have q24 := (Plot.app (@Frame.Code.legal_val G κ C V F X x q21) q23 :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
          (@legal_auto _ _ _ q5 q6 q21) q24 :); have q26 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q25 :); have q27 := (@legal_auto _ _ _ q5 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty
          (std b)) q21 :); have q28 := (Plot.app (@Frame.Code.legal_val G κ C V F Y y q21) q23 :); have q29 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 q28) :);
          (plot_ite (Plot.app (Plot.app (legal_and q21) q26) q29) (Plot.app (@Frame.legal_mass G κ C V F q21) q23) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q21) :)
        have q32 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q12 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          if std a ≤ x.val i ∧ std b ≤ y.val i then Frame.mass F i else 0) q31
        have q33 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) Scale.sum (instSummatorRElReval q16) (fun i => if std a ≤ x.val i ∧ std b ≤ y.val i then Frame.mass F i else 0) q32
        have q47 := fun (q34 : NSA.Probe) (q35 : Obj.El q34.obj → Obj.El q3) (q36 : Plot q35) => have q37 := (Plot.app (@Frame.Code.legal_val G κ C V F X x q34) q36 :); have q38 := (Transfer.Prog.plot_push _ (fun ρ => ℝ)
          (@legal_auto _ _ _ q5 q6 q34) q37 :); have q39 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q38 :); have q40 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q34 :);
          have q41 := (Plot.app (@Frame.Code.legal_val G κ C V F Y y q34) q36 :); have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (std b) q34 :); have q43 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _
          (fun ρ => ℝ) q40 q41) q42 :); have q44 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q43 :); have q45 := (@plot_ite q34 (fun i => Scale.R G) q12 _ (fun i => std a ≤ x.val (q35 i) ∧ y.val (q35 i) < std b) (fun i =>
          instDecidableAnd) (fun i => 1) (fun i => 0) (Plot.app (Plot.app (legal_and q34) q39) q44) (@legal_auto _ _ _ (Scale.instAllLegalR G) 1 q34) (@legal_auto _ _ _ (Scale.instAllLegalR G) 0 q34) :);
          (Plot.app (Plot.app (@Scale.legal_mul G q34) q45) (Plot.app (@Frame.legal_mass G κ C V F q34) q36) :)
        have q48 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q12 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          (if std a ≤ x.val i ∧ y.val i < std b then 1 else 0) * Frame.mass F i) q47
        have q49 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) Scale.sum (instSummatorRElReval q16) (fun i => (if std a ≤ x.val i ∧ y.val i < std b then 1 else 0) * Frame.mass F i) q48
        have q50 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q18 q19 _ (@instSupportCount q3 (@HFinset.univ q3 q15))
        have q51 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.sub _ q20 q33) q49 True.intro q0))
    intro i
    by_cases h : std a ≤ x.val i <;> simp [h]
    rcases lt_or_ge (y.val i) (std b) with k|k <;> simp [k]

lemma dist : Stat X Y (fun z => (z.1-z.2)^2) (X.d Y ^ 2) := by
  intro F x y
  refine ⟨_,?_,?_,Frame.Code.d_sq x y⟩
  · exact fun I => plot_fun fun J r x_1 a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Frame.Code.legal_res x J) ‹Plot x_1›)) (Plot.app (Frame.Code.legal_res y J) ‹Plot x_1›))
  intro i
  have e (u v) : ex (fun z => (z.1-z.2)^2) u v = (u-v)^2 := by (suffices q0 : ∀ (u v : ℝ), (fun z => (z.1 - z.2) ^ 2) (u, v) = (u - v) ^ 2 from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   have q18 := fun (q6 : ShelfModel.Stage) => have q16 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q6 u q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                     (fixed ℝ) _ u _ q7 (@Transfer.Prog.models_empty q6) q8 :); have q14 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q6 v q9) => have q12 := (Transfer.Prog.models_push _
                                                                     (fun ρ => ℝ) (fixed ℝ) _ v _ q9 q11 q10 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ((ρ.1.2, ρ.2).1 - (ρ.1.2, ρ.2).2) ^ 2) _ (fixed ℝ) _ q12
                                                                     (@Transfer.tr_std q6 Type ℝ) :); (Transfer.doneBase q6 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q14 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℝ) q16 :)
                                                                   have q22 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (u - v)
                                                                   have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 u q2) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                     (fixed ℝ) _ u _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q29 := (fun (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 v q4) => have q20 := (Transfer.Prog.models_push _
                                                                     (fun ρ => ℝ) (fixed ℝ) _ v _ q4 q19 q5 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q18) _ q20 :);
                                                                     have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub u v) _ q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
                                                                     (u - v) _ (fun i => q2 i - q4 i) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.tr_eq _ _ (ex (fun z => (z.1 - z.2) ^ 2) u v) _ _ _ q21
                                                                     (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q24) :); have q27 := (fun (q26 : ShelfModel.Sample) => q0 (q2 q26) (q4 q26) :); (Transfer.doneBase q1 _
                                                                     (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q29 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q31 :)
                                                                   exact Transfer.doneClose _ _ q33); clear u v; intro u v); rfl
  rw [e, Scale.R.val_pow]; unfold Frame.Code.res; apply AlmostEq.pow <;> (first
                                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 := x.val i
                                                                             let q3 := y.val i
                                                                             let q4 := q2 - q3
                                                                             have q5 := @Frame.Code.mod G κ C V F X x i
                                                                             have q6 := @Frame.Code.mod G κ C V F Y y i
                                                                             let q7 := Scale.R.val (Scale.res' G q2 q5 - Scale.res' G q3 q6)
                                                                             have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                             let q11 := Tropic.Step.two q10
                                                                             let q12 := q4 - q7
                                                                             let q13 := Scale.R.val (Scale.res G q3)
                                                                             let q14 := q3 - q13
                                                                             let q15 := Tropic.Step.one q10
                                                                             let q16 := Scale.R.val (Scale.res G q2)
                                                                             let q17 := q2 - q16
                                                                             let q18 : (Tropic.Basis q10) := { base := 19, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q14) fun h => q15) (Tropic.fork q10 2
                                                                                                                 (fun h => q12) (Tropic.fork q10 3 (fun h => q4) fun h => q3))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => q2) fun h =>
                                                                               Scale.R.val (Scale.res' G q2 q5) - Scale.R.val (Scale.res' G q3 q6)) (Tropic.fork q10 7 (fun h => q13) (Tropic.fork q10 8 (fun h => q16) fun h => q17))) }
                                                                             have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q18 3 q4 19 rfl rfl) _ _ (Tropic.spot_intro q10 q18 4 q3 19 rfl rfl) _ _
                                                                               (Tropic.spot_intro q10 q18 5 q2 19 rfl rfl) (Tropic.Op.subRow q10 q2 q3)
                                                                             have q20 := Tropic.spot_intro q10 q18 6 (Scale.R.val (Scale.res' G q2 q5) - Scale.R.val (Scale.res' G q3 q6)) 19 rfl rfl
                                                                             have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q10 q18 7 q13 19 rfl rfl) _ _ (Tropic.spot_intro q10 q18 8 q16 19 rfl rfl)
                                                                               (Tropic.Op.subRow q10 q16 q13)
                                                                             have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q21
                                                                             have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q18 9 q17 19 rfl rfl) _ _ (Tropic.spot_intro q10 q18 8 q16 19 rfl rfl) _ _
                                                                               (Tropic.spot_intro q10 q18 5 q2 19 rfl rfl) (Tropic.Op.subRow q10 q2 q16)
                                                                             have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 q14 _ (@Tropic.spot_intro q10 q18 0 q14 19 rfl rfl) q13 _
                                                                               (Tropic.spot_intro q10 q18 7 q13 19 rfl rfl) q3 _ (Tropic.spot_intro q10 q18 4 q3 19 rfl rfl) (@Tropic.Op.subRow q10 q3 q13)))
                                                                             have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 q12 _ (@Tropic.spot_intro q10 q18 2 q12 19 rfl rfl) _ _ q20 q4 _
                                                                               (Tropic.spot_intro q10 q18 3 q4 19 rfl rfl) (@Tropic.Op.subRow q10 q4 _))) _ q24
                                                                             have q26 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
                                                                             have q30 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q15 q14) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q6)
                                                                             have q32 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q15 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q5)
                                                                             have q35 := Tropic.checked q10 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                               (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
                                                                             have q45 := fun (q1 : ¬AlmostEq (Scale.v G) q4 q7) => have q29 := (fun (q28 : ¬Tropic.Cmp q10 (Scale.v G) q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :);
                                                                               have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                               (Tropic.spot_intro q10 q18 1 q15 19 rfl rfl) _ _ (Tropic.spot_intro q10 q18 2 q12 19 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30)
                                                                               (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q37 := (fun (q27 : Tropic.Cmp q10 q11 q12 q17) => have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                               (Tropic.spot_intro q10 q18 2 q12 19 rfl rfl) _ _ (Tropic.spot_intro q10 q18 9 q17 19 rfl rfl) q27 q31 (Tropic.Mag.twoMark q10 (Scale.v G)) :);
                                                                               have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q18 9 q17 19 rfl rfl) _ _ (Tropic.spot_intro q10 q18 1 q15 19 rfl rfl) q32
                                                                               (Tropic.Step.cmp_link _ _ _ _ q27 q31) _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :); (Tropic.Mag.finish _ _ q36 :) :);
                                                                               have q38 := (Tropic.Lin.ofSmall q10 q18 false q12 true q17 (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q10 q18 9 q17 19 rfl rfl) q37 :);
                                                                               have q42 := (fun (q8 : ¬Tropic.Cmp q10 q11 q12 q14) => have q39 := (Tropic.Lin.ofSmall q10 q18 false q12 false q14 (Tropic.Pack.spot (Nat.pow 19 0))
                                                                               (Tropic.spot_intro q10 q18 0 q14 19 rfl rfl) q8 :); have q40 := (Tropic.Lin.plus q10 q18 false q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q38
                                                                               (Tropic.Pack.spot (Nat.pow 19 0)) q39 :); (Tropic.Lin.finish q10 q18 false q12 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q10 _ 2 q12 19 rfl rfl)
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                                               (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
                                                                               (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                               (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q40) 0
                                                                               (@Tropic.checked q10 q18 _ 19 rfl rfl) q31 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q31 :);
                                                                               have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                               (@Tropic.Op.impApp _ _ (@Scale.res_approx G q3) q6)) q43 _ (@Tropic.Mag.plus q10 q18 _ _ q33 _ (@Tropic.Mag.weak q10 q18 _ q11 q12 _
                                                                               (Tropic.spot_intro q10 q18 2 q12 19 rfl rfl) q14 _ (Tropic.spot_intro q10 q18 0 q14 19 rfl rfl) (Classical.byContradiction q42) q31 (Tropic.Mag.twoMark q10
                                                                               (Scale.v G)))) (@Tropic.checked q10 q18 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :)
                                                                             exact Classical.byContradiction q45)
                                                                          | (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 := x.val i - y.val i
                                                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                             let q6 := Tropic.Step.one q5
                                                                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                             let q10 := Tropic.Step.two q5
                                                                             have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => y.val i) fun h =>
                                                                               x.val i) }) 1 q2 7 rfl rfl
                                                                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => y.val i) fun h =>
                                                                               x.val i) }) 2 (y.val i) 7 rfl rfl
                                                                             have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => y.val i) fun h =>
                                                                               x.val i) }) 3 (x.val i) 7 rfl rfl
                                                                             have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q5 (x.val i) (y.val i))
                                                                             have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                                             have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => y.val i) fun h =>
                                                                               x.val i) }) 0 q6 7 rfl rfl
                                                                             have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => y.val i) fun h =>
                                                                               x.val i) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                                             have q29 := fun (q1 : ¬Grow (Scale.v G) q2 1) => have q19 := (fun (q16 : Tropic.Cmp q5 q10 q2 (x.val i)) => have q17 := (Tropic.Mag.plus _ _ _ _
                                                                               (@Tropic.Mag.weak q5 _ _ _ _ _ q13 q6 _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) (@Frame.Code.mod G κ C V F X x i) (@Tropic.Step.cmp_link q5 q10 q2 _ q16
                                                                               (@Tropic.Step.cmp_z q5 _ q2 q6 q1)) (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q11 _ _ q13 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1)
                                                                               (@Tropic.Mag.twoMark q5 _)) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q11 q1 q8 _ q17
                                                                               (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q22 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 (y.val i)) =>
                                                                               have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q13 q19) (Tropic.Pack.spot
                                                                               (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _
                                                                               (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :);
                                                                               have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :);
                                                                               have q25 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q24 (@Frame.Code.mod G κ C V F Y y i) q23 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                                                                               have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q11 _ _ q12 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5
                                                                               (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q11 q1 q8 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                                             exact Classical.byContradiction q29))

set_option maxHeartbeats 4000000 in
lemma tail (a) :
    Stat X Y (fun z => callSq (z.1-z.2) a) (X.tail Y (G.ofReal a) ^ 2) := by
  intro F x y
  rw [X.tail_eq_val]
  refine ⟨_,?_,?_,Frame.Code.d_sq ((x.shift _ _).sup y) y⟩
  · exact fun I => plot_fun fun J r x_1 a_1 => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Frame.Code.legal_res (Frame.Code.sup (Frame.Code.shift x (↑(Scale.ofReal G a)) (Scale.R.mod
    (Scale.ofReal G a))) y) J) ‹Plot x_1›)) (Plot.app (Frame.Code.legal_res y J) ‹Plot x_1›))
  intro i
  have e (u v) : ex (fun z => callSq (z.1-z.2) a) u v =
      max (u-v+std a) 0 ^ 2 := by (suffices q0 : ∀ (u v : ℝ), (fun z => callSq (z.1 - z.2) a) (u, v) = max (u - v + a) 0 ^ 2 from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let q4 := fixed ℝ
                                      have q19 := fun (q7 : ShelfModel.Stage) => have q17 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q7 u q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q8
                                        (@Transfer.Prog.models_empty q7) q9 :); have q15 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7 v q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ v _ q10 q12 q11 :);
                                        have q14 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => callSq ((ρ.1.2, ρ.2).1 - (ρ.1.2, ρ.2).2) a) _ q4 _ q13 (@Transfer.tr_std q7 Type ℝ) :); (Transfer.doneBase q7 _ q14 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℝ) q17 :)
                                      let q23 := u - v + std a
                                      have q24 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (max q23 0)
                                      have q25 := @instAddHy._proof_1 ℝ Real.instAdd (u - v) (std a)
                                      have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 u q2) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ u _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q37 := (fun (q5 : ShelfModel.Sample → ℝ) (q6 : Rep q1 v q5) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ v _ q5 q20 q6 :);
                                        have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q19) _ q21 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub u v) _ q21 :);
                                        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (u - v) _ (fun i => q2 i - q5 i) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _
                                        (std a) _ (fun i => a) q27 (@Transfer.tr_std q1 ℝ a) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q23 _ (fun i => q2 i - q5 i + a) (@Transfer.Prog.models_empty q1)
                                        (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q28) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) q29 (@Transfer.tr_std q1 ℝ 0) :);
                                        have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax q23 0) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (max q23 0) _ (fun i => max
                                        (q2 i - q5 i + a) 0) (@Transfer.Prog.models_empty q1) q31 :); have q33 := (Transfer.tr_eq _ _ (ex (fun z => callSq (z.1 - z.2) a) u v) _ _ _ q22 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q32) :);
                                        have q35 := (fun (q34 : ShelfModel.Sample) => q0 (q2 q34) (q5 q34) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q33 q35) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                        (@Transfer.tr_std q1 Type ℝ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q39 :)
                                      exact Transfer.doneClose _ _ q41); clear u v; intro u v); rfl
  rw [e, Frame.Code.res_sup, Frame.Code.res_shift, Scale.res_val, Scale.R.val_pow]
  have : (G.ofReal a).val = std a := rfl
  unfold Frame.Code.res
  apply AlmostEq.pow <;> (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             let q2 := max (x.val i - y.val i + std a) 0
                             have q3 := @Frame.Code.mod G κ C V F X x i
                             let q4 := Scale.res' G (x.val i) q3 + Scale.ofReal G a
                             have q5 := @Frame.Code.mod G κ C V F Y y i
                             let q6 := Scale.res' G (y.val i) q5
                             let q7 := Scale.R.val (max q4 q6 - q6)
                             have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                             let q11 := max (Scale.R.val q4) (Scale.R.val q6)
                             let q12 := Scale.R.val (Scale.res G (y.val i))
                             let q13 := Tropic.Op.sub q10 q11 q12
                             let q14 := y.val i - q12
                             let q15 := q2 - q7
                             let q16 := Tropic.Op.sub q10 q2 (Tropic.Step.zero q10)
                             let q17 := Scale.R.val (Scale.res' G (x.val i) q3) + Scale.R.val (Scale.ofReal G a)
                             let q18 := Tropic.Op.sub q10 q11 q17
                             let q19 := x.val i - Scale.R.val (Scale.res G (x.val i))
                             let q20 : (Tropic.Basis q10) := { base := 35, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q14) fun h => Tropic.Step.one q10) (Tropic.fork q10 2 (fun h => q15)
                                                                 fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => x.val i - y.val i) fun h => y.val i) (Tropic.fork q10 6 (fun h => x.val i) (Tropic.fork q10 7 (fun h => std a)
                                                                 fun h => x.val i - y.val i + std a)))) (Tropic.fork q10 13 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => Tropic.Op.sub q10 q2 (x.val i - y.val i + std a)) fun h => q2)
                               (Tropic.fork q10 11 (fun h => q16) (Tropic.fork q10 12 (fun h => Tropic.Step.zero q10) fun h => Scale.R.val (Scale.res G (x.val i))))) (Tropic.fork q10 15 (Tropic.fork q10 14 (fun h => q17) fun h => q18)
                               (Tropic.fork q10 16 (fun h => q11) (Tropic.fork q10 17 (fun h => q12) fun h => q19)))) }
                             have q21 := Tropic.spot_intro q10 q20 4 (x.val i - y.val i) 35 rfl rfl
                             have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q10 q20 5 (y.val i) 35 rfl rfl) _ _ (Tropic.spot_intro q10 q20 6 (x.val i) 35 rfl rfl) (Tropic.Op.subRow q10 (x.val i) (y.val i))
                             have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q20 _ _ q21 _ _ (@Tropic.spot_intro q10 q20 7 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 8 _ 35 rfl rfl) rfl)
                             have q24 := Tropic.spot_intro q10 q20 12 (Tropic.Step.zero q10) 35 rfl rfl
                             have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q20 11 q16 35 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro q10 q20 10 q2 35 rfl rfl) (Tropic.Op.subRow q10 q2 (Tropic.Step.zero q10))
                             have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 8 _ 35 rfl rfl) q2 _
                               (@Tropic.spot_intro q10 q20 10 q2 35 rfl rfl) (@Tropic.Op.subRow q10 q2 _))) _ q25
                             have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23) _ q26
                             have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) _ _ (Tropic.spot_intro q10 q20 17 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q20 5 (y.val i) 35 rfl rfl) (Tropic.Op.subRow q10
                               (y.val i) q12)
                             have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q19 _ (@Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 13 _ 35 rfl rfl) _ _
                               (Tropic.spot_intro q10 q20 6 (x.val i) 35 rfl rfl) (@Tropic.Op.subRow q10 _ _))) _ q28
                             have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q13 _ (@Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) q12 _ (@Tropic.spot_intro q10 q20 17 q12 35 rfl rfl) q11 _
                               (@Tropic.spot_intro q10 q20 16 q11 35 rfl rfl) (@Tropic.Op.subRow q10 q11 q12))) _ q29
                             have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 7 _ 35 rfl rfl) q17 _
                               (@Tropic.spot_intro q10 q20 14 q17 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q20 q18 _ (@Tropic.spot_intro q10 q20 15 q18 35 rfl rfl) q17 _ (@Tropic.spot_intro q10 q20 14 q17 35 rfl rfl) q11 _
                               (@Tropic.spot_intro q10 q20 16 q11 35 rfl rfl) (@Tropic.Op.subRow q10 q11 q17))) _ q30
                             have q32 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q31)
                             have q33 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q10))
                             have q34 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q10 q20 9 _ 35 rfl rfl) (@Tropic.Op.maxX q10 _ _)
                             have q35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q24 q33) (Tropic.Pack.spot (Nat.pow 35 9)) q34
                             have q37 := Tropic.spot_intro q10 q20 1 (Tropic.Step.one q10) 35 rfl rfl
                             have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q20 _ (@Tropic.Lin.rzNeg q10 q20 _ q22) _ (@Tropic.Lin.radd q10 q20 _ _ q21 _ _ (@Tropic.spot_intro q10 q20 7 _ 35 rfl rfl) _ _
                               (@Tropic.spot_intro q10 q20 8 _ 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 8 _ 35 rfl rfl) q2 _
                               (Tropic.spot_intro q10 q20 10 q2 35 rfl rfl) (@Tropic.Op.subRow q10 q2 _)) _ (@Tropic.Lin.rzNeg q10 q20 _ q25))
                             have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 7 _ 35 rfl rfl) q17 _
                               (@Tropic.spot_intro q10 q20 14 q17 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q18 _ (@Tropic.spot_intro q10 q20 15 q18 35 rfl rfl) q17 _
                               (@Tropic.spot_intro q10 q20 14 q17 35 rfl rfl) q11 _ (@Tropic.spot_intro q10 q20 16 q11 35 rfl rfl) (@Tropic.Op.subRow q10 q11 q17)))
                             have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) _ _ (Tropic.spot_intro q10 q20 17 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q20 16 q11 35 rfl rfl) (Tropic.Op.subRow q10 q11 q12)
                             have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (@Tropic.Lin.rzPlus q10 q20 _ (@Tropic.Lin.radd q10 q20 q19 _ (@Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 13 _ 35 rfl rfl) _ _
                               (Tropic.spot_intro q10 q20 6 (x.val i) 35 rfl rfl) (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.rzNeg q10 q20 _ q28))
                             have q43 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q42)
                             have q44 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q10))
                             have q51 := Tropic.Lin.ofGood _ _ true q16 false _ _ (Tropic.spot_intro q10 q20 15 q18 35 rfl rfl) (Tropic.Op.maxX q10 q17 q12)
                             let q53 := Tropic.Step.two q10
                             have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 9 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 8 _ 35 rfl rfl) q2 _ (Tropic.spot_intro q10 q20 10 q2 35 rfl rfl)
                               (@Tropic.Op.subRow q10 q2 _)) _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 _ _ (@Tropic.spot_intro q10 q20 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q20 7 _ 35 rfl rfl) q17 _
                               (@Tropic.spot_intro q10 q20 14 q17 35 rfl rfl) rfl))
                             have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q20 _ (@Tropic.Lin.rzNeg q10 q20 _ q22) _ (@Tropic.Lin.radd q10 q20 _ _ q21 _ _ (@Tropic.spot_intro q10 q20 7 _ 35 rfl rfl) _ _
                               (@Tropic.spot_intro q10 q20 8 _ 35 rfl rfl) rfl)) _ q55
                             have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q18 _ (Tropic.spot_intro q10 q20 15 q18 35 rfl rfl) q17 _ (@Tropic.spot_intro q10 q20 14 q17 35 rfl rfl) q11 _
                               (Tropic.spot_intro q10 q20 16 q11 35 rfl rfl) (@Tropic.Op.subRow q10 q11 q17))) _ q41
                             have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q15 _ (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) q13 _ (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) q2 _
                               (Tropic.spot_intro q10 q20 10 q2 35 rfl rfl) (@Tropic.Op.subRow q10 q2 q13))) _ (@Tropic.Lin.rzPlus q10 q20 _ (@Tropic.Lin.radd q10 q20 q19 _ (@Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) _ _
                               (@Tropic.spot_intro q10 q20 13 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q20 6 (x.val i) 35 rfl rfl) (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.rzNeg q10 q20 _ q28))
                             have q59 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q58)
                             have q66 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) (Tropic.Step.one q10) q14) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q5)
                             have q87 := Tropic.Lin.rzPlus _ _ _ q25 _ (@Tropic.Lin.rzNeg q10 q20 _ (@Tropic.Lin.radd q10 q20 q15 _ (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) q13 _ (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) q2 _
                               (Tropic.spot_intro q10 q20 10 q2 35 rfl rfl) (@Tropic.Op.subRow q10 q2 q13)))
                             have q88 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q87) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Lin.ofGood _ _ false q15 true _ _ q24 rfl)
                             have q121 := Tropic.checked q10 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot
                               (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.spot
                               (Nat.pow 35 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) 1))) 35 rfl rfl
                             have q146 := Tropic.checked q10 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))) 35 rfl rfl
                             have q148 := fun (q1 : ¬AlmostEq (Scale.v G) q2 q7) => have q65 := (fun (q64 : ¬Tropic.Cmp q10 (Scale.v G) (Tropic.Step.one q10) q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q64) :);
                               have q67 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q65) (Tropic.Step.cmp_z _ _ _ _ q66) :); have q69 := (fun (q63 : Tropic.Cmp q10 q53 q15 q19) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) _ _ q37 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q3)) (Tropic.Step.cmp_link _ _ _ _ q63 q67) _ (@Tropic.Mag.plus q10 q20 _ _
                               (@Tropic.Mag.weak q10 q20 _ _ _ _ q37 q15 _ (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) (Classical.byContradiction q65) (Tropic.Step.cmp_z _ _ _ _ q66) (@Tropic.Mag.rootMark q10 _)) _
                               (@Tropic.Mag.weak q10 q20 _ q53 q15 _ (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) q19 _ (Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) q63 q67 (@Tropic.Mag.twoMark q10 _)))
                               (@Tropic.checked q10 q20 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :) :); have q70 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) q69 :); have q73 := (fun
                               (q71 : Tropic.Cmp q10 q53 q15 q14) => have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) _ _ q37 q66 (Tropic.Step.cmp_link _ _ _ _ q71 q67) _
                               (@Tropic.Mag.plus q10 q20 _ _ (@Tropic.Mag.weak q10 q20 _ _ _ _ q37 q15 _ (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) (Classical.byContradiction q65) (Tropic.Step.cmp_z _ _ _ _ q66)
                               (@Tropic.Mag.rootMark q10 _)) _ (@Tropic.Mag.weak q10 q20 _ q53 q15 _ (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) q14 _ (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) q71 q67 (@Tropic.Mag.twoMark q10 _)))
                               (@Tropic.checked q10 q20 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) q73 :);
                               have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q70 (Tropic.Pack.spot (Nat.pow 35 0)) q74 :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _
                               (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) (Classical.byContradiction q65) (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q113 := (fun
                               (q36 : ¬Tropic.Good q10 false false q16) => have q46 := (fun (q45 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q2 (x.val i - y.val i + std a))) => q36 (@Tropic.Op.maxComp q10 _ _ q45) :);
                               have q47 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q10 q20 9 _ 35 rfl rfl) q47 :);
                               have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q24 q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q48 :);
                               have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q43) _ q49 :); have q60 := (Tropic.Lin.ofGood _ _ false q15 true _ _ (@Tropic.spot_intro q10 q20 9 _ 35 rfl rfl)
                               (Classical.byContradiction q46) :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q15 _ q59) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q60 :); have q78 := (fun
                               (q54 : Tropic.Good q10 false false q18) => have q62 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q10 q20 15 q18 35 rfl rfl) q54 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                               (Nat.pow 35 15)) q62 _ q75 :); (Tropic.Lin.finish q10 q20 false q15 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
                               (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.spot (Nat.pow 35 0))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q76) 0 (@Tropic.checked q10 q20 _ 35 rfl rfl) q67 :) :);
                               have q80 := (fun (q52 : Tropic.Cmp q10 q53 q16 q13) => Tropic.Step.cmp_link _ _ _ _ q52 q36 (Tropic.Op.maxComp q10 q17 q12 q78) :); have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                               (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 15)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q81 :); have q92 := (fun
                               (q90 : Tropic.Cmp q10 q53 q15 q13) => Tropic.Step.cmp_link _ _ _ _ q90 q67 (Tropic.Op.maxComp q10 q17 q12 q78) :); have q93 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                               (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) q92 :); have q96 := (fun (q86 : ¬Tropic.Cmp q10 q53 q15 q16) => have q89 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                               (Tropic.spot_intro q10 q20 11 q16 35 rfl rfl) q86 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q89 (Tropic.Pack.spot (Nat.pow 35 3)) q93 :);
                               (Tropic.Lin.finish q10 q20 false q15 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.plus
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q94) 0 (@Tropic.checked q10 q20 _ 35 rfl rfl) q67 :) :);
                               have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) _ _ (Tropic.spot_intro q10 q20 11 q16 35 rfl rfl) (Classical.byContradiction q96) q67 (Tropic.Mag.twoMark q10
                               (Scale.v G)) :); have q101 := (fun (q83 : Tropic.Promo q10 true q16 q19) => have q84 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q83) q36 :); have q98 := (Tropic.Mag.weak _ _ _ q53 _ _
                               (Tropic.spot_intro q10 q20 11 q16 35 rfl rfl) _ _ (Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q83) q36 (Tropic.Mag.twoMark q10 (Scale.v G)) :);
                               have q99 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q97 _ q98) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) _ _ q37 (@Iff.mp _ _ (@Iff.refl _)
                               (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q3)) q84 _ q99 (@Tropic.checked q10 q20 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :) :); have q102 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                               (Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) q101 :); have q108 := (fun (q106 : Tropic.Good q10 true true q16) => have q107 := (Tropic.Step.sign_zero _ q16 (@Tropic.Op.maxY q10 _ _) q106 :); (q36 q107 :) :);
                               have q110 := (fun (q38 : ¬Tropic.Promo q10 false q16 q14) => have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) q38 :); have q104 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q102 (Tropic.Pack.spot (Nat.pow 35 0)) q103 :); have q105 := (Tropic.Lin.plus _ _ _ _ _ q50 _ (Tropic.Lin.plus _ _ _ _ _ q82 _ q104) :);
                               (Tropic.Lin.finish q10 q20 true q16 true (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.spot_intro q10 q20 11 q16 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18))
                               (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot
                               (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.spot
                               (Nat.pow 35 0))))) q105 0 (@Tropic.checked q10 q20 _ 35 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110) :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) _ _ q37 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q5)) (Tropic.Step.cmp_link _ q53 _ _ q111 q36) _
                               (@Tropic.Mag.plus q10 q20 _ _ q85 _ (@Tropic.Mag.plus q10 q20 _ _ q97 _ (@Tropic.Mag.weak q10 q20 _ q53 q16 _ (Tropic.spot_intro q10 q20 11 q16 35 rfl rfl) q14 _
                               (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) q111 q36 (Tropic.Mag.twoMark q10 (Scale.v G))))) (@Tropic.checked q10 q20 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q112 :) :);
                               have q114 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q113) :); have q115 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q10 q20 11 q16 35 rfl rfl) q114 :);
                               have q118 := (Tropic.Lin.ofGood _ _ false q15 true _ _ (Tropic.spot_intro q10 q20 11 q16 35 rfl rfl) (Classical.byContradiction q113) :); have q123 := (fun (q117 : ¬Tropic.Cmp q10 q53 q15 q13) =>
                               have q119 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) q117 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q118
                               (Tropic.Pack.spot (Nat.pow 35 3)) q119 :); (Tropic.Lin.finish q10 q20 false q15 true (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 35 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q120) 0 q121 q67 :) :); have q125 := (fun
                               (q116 : ¬Tropic.Good q10 false false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q67 (Tropic.Op.maxComp q10 q17 q12 q116) :); have q126 := (Tropic.Step.of_zero _ _ true
                               (Classical.byContradiction q125) :); have q127 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q10 q20 15 q18 35 rfl rfl) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 35 11))) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q127 :); have q130 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q67 :); have q133 := (fun
                               (q129 : Tropic.Promo q10 false q13 q19) => have q131 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q129) q130 :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) _ _ q37 (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q3)) q131 _ (@Tropic.Mag.plus q10 q20 _ _ q85 _ (@Tropic.Mag.plus q10 q20 _ _
                               (@Tropic.Mag.weak q10 q20 _ q53 q15 _ (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) q13 _ (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) (Classical.byContradiction q123) q67 (Tropic.Mag.twoMark q10
                               (Scale.v G))) _ (@Tropic.Mag.weak q10 q20 _ q53 q13 _ (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) q19 _ (Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q129) q130
                               (Tropic.Mag.twoMark q10 (Scale.v G))))) (@Tropic.checked q10 q20 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q132 :) :); have q134 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                               (Tropic.spot_intro q10 q20 18 q19 35 rfl rfl) q133 :); have q141 := (fun (q138 : Tropic.Good q10 true true q13) => have q139 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q10 q17 q12) q138 :);
                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q67 q139 :) :); have q143 := (fun (q8 : ¬Tropic.Promo q10 true q13 q14) => have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                               (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) q8 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 18)) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q135 :);
                               have q137 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) _ (Tropic.Lin.plus _ _ _ _ _ q128 _ q136) :); (Tropic.Lin.finish q10 q20 true q13 true (Tropic.Pack.spot (Nat.pow 35 3))
                               (@Tropic.spot_intro q10 _ 3 q13 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4))
                               (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot
                               (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot
                               (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 35 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))))
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 35 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))))) q137 0 (@Tropic.checked q10 q20 _ 35 rfl rfl) q141 :) :);
                               have q144 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q143) :); have q145 := (Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.plus q10 q20 _ _ (@Tropic.Mag.weak q10 q20 _ q53 q15 _
                               (Tropic.spot_intro q10 q20 2 q15 35 rfl rfl) q13 _ (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) (Classical.byContradiction q123) q67 (Tropic.Mag.twoMark q10 (Scale.v G))) _
                               (@Tropic.Mag.weak q10 q20 _ q53 q13 _ (Tropic.spot_intro q10 q20 3 q13 35 rfl rfl) q14 _ (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) q144 q130 (Tropic.Mag.twoMark q10 (Scale.v G)))) :);
                               have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q20 0 q14 35 rfl rfl) _ _ q37 q66 (Tropic.Step.cmp_link _ q53 _ _ q144 q130) _ q145 q146 :); (Tropic.Mag.finish _ _ q147 :)
                             exact Classical.byContradiction q148)
                          | (set_option backward.isDefEq.respectTransparency false in
                             let q2 := max (x.val i - y.val i + std a) 0
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                             let q9 := Tropic.Op.sub q5 q2 (Tropic.Step.zero q5)
                             let q10 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std a) (Tropic.fork q5 3 (fun h =>
                                                                q9) fun h => x.val i - y.val i))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => y.val i) fun h => x.val i) (Tropic.fork q5 7 (fun h => x.val i - y.val i + std a)
                               (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 q2 (x.val i - y.val i + std a)) fun h => Tropic.Step.zero q5))) }
                             have q11 := Tropic.spot_intro q5 q10 4 (x.val i - y.val i) 19 rfl rfl
                             have q12 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q5 q10 5 (y.val i) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q10 6 (x.val i) 19 rfl rfl) (Tropic.Op.subRow q5 (x.val i) (y.val i))
                             have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro q5 q10 2 (std a) 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 7 _ 19 rfl rfl) rfl
                             have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q13
                             have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 7 _ 19 rfl rfl) q2 _ (@Tropic.spot_intro q5 q10 1 q2 19 rfl rfl)
                               (@Tropic.Op.subRow q5 q2 _)) _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q9 _ (@Tropic.spot_intro q5 q10 3 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 9 _ 19 rfl rfl) q2 _
                               (@Tropic.spot_intro q5 q10 1 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                             have q16 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                             have q17 := Tropic.spot_intro q5 q10 9 (Tropic.Step.zero q5) 19 rfl rfl
                             have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                             have q20 := Tropic.spot_intro q5 q10 0 (Tropic.Step.one q5) 19 rfl rfl
                             let q22 := Tropic.Step.two q5
                             have q23 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 q10 _ (@Tropic.Lin.radd q5 q10 q9 _ (@Tropic.spot_intro q5 q10 3 q9 19 rfl rfl) _ _ q17 q2 _ (Tropic.spot_intro q5 q10 1 q2 19 rfl rfl)
                               (@Tropic.Op.subRow q5 q2 _)))
                             have q62 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl
                             have q64 := fun (q1 : ¬Grow (Scale.v G) q2 1) => have q26 := (Tropic.Step.cmp_z q5 (Scale.v G) q2 (Tropic.Step.one q5) q1 :); have q28 := (fun (q21 : ¬Tropic.Cmp q5 q22 q2 q9) =>
                               have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q10 3 q9 19 rfl rfl) q21 :); have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9))
                               (Tropic.Lin.ofGood _ _ false q2 false _ _ q17 rfl) (Tropic.Pack.spot (Nat.pow 19 3)) q24 :); (Tropic.Lin.finish q5 q10 false q2 false (Tropic.Pack.spot (Nat.pow 19 1))
                               (Tropic.spot_intro q5 q10 1 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q25) 0
                               (@Tropic.checked q5 q10 _ 19 rfl rfl) q26 :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26 :); have q34 := (fun (q19 : Tropic.Promo q5 true q9 (x.val i)) =>
                               have q30 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q19) q29 :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 6 (x.val i) 19 rfl rfl) _ _ q20
                               (@Frame.Code.mod G κ C V F X x i) q30 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.plus q5 q10 _ _ (@Tropic.Mag.weak q5 q10 _ q22 q2 _
                               (Tropic.spot_intro q5 q10 1 q2 19 rfl rfl) q9 _ (Tropic.spot_intro q5 q10 3 q9 19 rfl rfl) (Classical.byContradiction q28) q26 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q22 q9 _
                               (Tropic.spot_intro q5 q10 3 q9 19 rfl rfl) _ _ (Tropic.spot_intro q5 q10 6 (x.val i) 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q19) q29 (@Tropic.Mag.twoMark q5 _))) :);
                               have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q10 1 q2 19 rfl rfl) q1 q7 _ q32 (@Tropic.checked q5 q10 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :);
                               have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q10 6 (x.val i) 19 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9))
                               (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q17 q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q35 :); have q42 := (fun (q37 : Tropic.Promo q5 false q9 (y.val i)) =>
                               have q38 := (Tropic.Step.cmp_link _ q22 _ _ (Tropic.Step.promo_cmp _ _ _ _ q37) q29 :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 5 (y.val i) 19 rfl rfl) _ _ q20
                               (@Frame.Code.mod G κ C V F Y y i) q38 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q5 q10 _ _ (@Tropic.Mag.weak q5 q10 _ q22 q2 _
                               (Tropic.spot_intro q5 q10 1 q2 19 rfl rfl) q9 _ (Tropic.spot_intro q5 q10 3 q9 19 rfl rfl) (Classical.byContradiction q28) q26 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q10 _ q22 q9 _
                               (Tropic.spot_intro q5 q10 3 q9 19 rfl rfl) _ _ (Tropic.spot_intro q5 q10 5 (y.val i) 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q37) q29 (@Tropic.Mag.twoMark q5 _))) :);
                               have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q10 1 q2 19 rfl rfl) q1 q7 _ q40 (@Tropic.checked q5 q10 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :);
                               have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q10 5 (y.val i) 19 rfl rfl) q42 :); have q47 := (fun (q45 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q2
                               (x.val i - y.val i + std a))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26 (@Tropic.Op.maxComp q5 _ _ q45) :); have q48 := (Tropic.Step.of_zero _ _ true
                               (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q5 q10 8 _ 19 rfl rfl) q48 :); have q56 := (fun (q53 : Tropic.Good q5 true true q9) =>
                               have q54 := (Tropic.Step.sign_zero _ q9 (@Tropic.Op.maxY q5 _ _) q53 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q26 q54 :) :); have q58 := (fun (q8 : ¬Tropic.Promo q5 true q9 (std a)) =>
                               have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q10 2 (std a) 19 rfl rfl) q8 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q44
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q43 _ q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.plus _ _ _ _ _ q16 _ q36) _ q51 :); (Tropic.Lin.finish q5 q10 true q9 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q5 _ 3 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 19 8)))))) q52 0 (@Tropic.checked q5 q10 _ 19 rfl rfl) q56 :) :); have q59 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58) :);
                               have q60 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q10 2 (std a) 19 rfl rfl) _ _ q20 (And.left (trop_std a)) (Tropic.Step.cmp_link _ q22 _ _ q59 q29) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                               have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.plus q5 q10 _ _ (@Tropic.Mag.weak q5 q10 _ q22 q2 _ (Tropic.spot_intro q5 q10 1 q2 19 rfl rfl) q9 _ (Tropic.spot_intro q5 q10 3 q9 19 rfl rfl)
                               (Classical.byContradiction q28) q26 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q10 _ q22 q9 _ (Tropic.spot_intro q5 q10 3 q9 19 rfl rfl) _ _ (Tropic.spot_intro q5 q10 2
                               (std a) 19 rfl rfl) q59 q29 (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q5 q10 1 q2 19 rfl rfl) q1 q7 _ q61 q62 :);
                               (Tropic.Mag.finish _ _ q63 :)
                             exact Classical.byContradiction q64))

end Stat

namespace Panels

abbrev Dial := Gate × Vec

def raw (c : Book V) (p : Dial) (l : Path) : V.Flag :=
  c.flag (vector p.2) (relay (compress p.1) l)

/-- Positive-functional bridge. -/
def Moment (p q : Dial) (f : Test) (r : ℝ) : Prop :=
  ∃ a : Path → G.R, P.Quote a r ∧ ∀ l, Stat (raw c p l) (raw c q l) f (a l)

variable {P} {p q : Dial} {f g : Test} {r s : ℝ}

lemma Moment.add (hf : P.Moment p q f r) (hg : P.Moment p q g s) :
    P.Moment p q (f+g) (r+s) := by
  obtain ⟨a,x,h⟩ := hf; obtain ⟨b,y,k⟩ := hg
  exact ⟨_,x.add y, fun l => (h l).add (k l)⟩

lemma Moment.smul (t) (hf : P.Moment p q f r) :
    P.Moment p q (t • f) (t*r) := by
  obtain ⟨a,x,h⟩ := hf
  exact ⟨_,x.smul t, fun l => (h l).smul t⟩

lemma Moment.sub (hf : P.Moment p q f r) (hg : P.Moment p q g s) :
    P.Moment p q (f-g) (r-s) := by
  simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

lemma Moment.mono (hf : P.Moment p q f r) (hg : P.Moment p q g s) (h : f ≤ g) :
    r ≤ s := by
  obtain ⟨a,x,u⟩ := hf; obtain ⟨b,y,v⟩ := hg
  exact x.le y (fun l => (u l).mono (v l) h)

variable (P)

lemma moment_rect (p q) (x y) :
    P.Moment p q ((rect x y).indicator 1)
      (gap (P.panel (p.1,p.2,x)) (P.panel (q.1,q.2,y))) :=
  ⟨_,P.cost _ _, fun _ => Stat.gap x y⟩

lemma moment_zero (p q) : P.Moment p q 0 0 := by
  simpa using (P.moment_rect p q 0 0).smul 0

end Panels
end OAI.NumberTheory.ShaFiniteness.Pod
