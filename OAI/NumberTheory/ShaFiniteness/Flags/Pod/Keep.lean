-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Stat
import OAI.NumberTheory.RankCircuits.Flags.Curvature

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
  {c : Book V}
variable {L : Type*} [RankLat L] {ρ : GateAction L} {S : CompleteSublattice L}
  (P : Panels c ρ S)

namespace Panels

open Window (totalVec keys)

variable {g : Gate} {neg : Bool} {A B : Window}

lemma legal_raw (c : Book V) (p) : Legal (raw c p) := by unfold raw; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (c.legal J) (legal_auto (vector p.2) J)) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay (compress p.1))) J) ‹Plot x›))

private theorem chain (pos : 0 < V.dim) {x y z : Path → V.Flag}
    (lx : Legal x) (ly : Legal y) (lz : Legal z)
    (hxy : precision.Tiny ((ravg fun l => (x l).d (y l) ^ 2)/V.dim).val)
    (hyz : precision.Tiny ((ravg fun l => (y l).d (z l) ^ 2)/V.dim).val) :
    HasSt ((ravg fun l => (x l).d (z l) ^ 2)/V.dim) 0 := by
  have hi : (ravg fun l => (x l).d (z l) ^ 2)/V.dim ≤
      2 * (((ravg fun l => (x l).d (y l) ^ 2)/V.dim) + ((ravg fun l => (y l).d (z l) ^ 2)/V.dim)) := by
    rw [← add_div, ← mul_div_assoc, ← ravg_add (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app
      (ly J) ‹Plot x_1›))) (by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (ly J) ‹Plot x›)) (Plot.app
      (lz J) ‹Plot x›))), ← ravg_mul _ (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app
                                             (lx J) ‹Plot x_1›)) (Plot.app (ly J) ‹Plot x_1›)))) (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (ly J) ‹Plot x_1›)) (Plot.app
      (lz J) ‹Plot x_1›))))]
    refine div_le_div_of_nonneg_right (ravg_mono (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app
      (lz J) ‹Plot x_1›))) (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto 2 J)) (Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app
      (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app (ly J) ‹Plot x_1›)))) (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app
      (ly J) ‹Plot x_1›)) (Plot.app (lz J) ‹Plot x_1›))))) (fun l => ?_)) pos.le
    unfold HX.Obj.Flag.d
    generalize (x l).finePt = X; generalize (y l).finePt = Y; generalize (z l).finePt = Z
    nlinarith [X.d_triangle Y Z, X.d_nonneg Z, sq_nonneg (X.d Y - Y.d Z)]
  have lo : 0 ≤ (ravg fun l => (x l).d (z l) ^ 2)/V.dim :=
    div_nonneg ((ravg_const 0).symm.le.trans (ravg_mono (by exact fun I => plot_fun fun J r x a => legal_auto 0 J) (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app
      (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x_1›)) (Plot.app (lz J) ‹Plot x_1›))) (fun _ => sq_nonneg _)))
      pos.le
  apply HasSt.val.mp
  apply HasSt.zero.of_approx
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q3 := @instHFiniteArr _ _ instHFiniteKeys (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q4 := @instHFiniteProdObj _ _ q3 (@instHFiniteFixedOfFinite _ Bool.instFinite)
   have q5 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q4
   have q6 := @lane_nonempty Keys lanes
   let q7 := Scale.R.val ((ravg fun l => HX.Obj.Flag.d (x l) (z l) ^ 2) / HX.Obj.dim V)
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Scale.R.val (ravg fun l => HX.Obj.Flag.d (x l) (z l) ^ 2) / Scale.R.val (HX.Obj.dim V)
   let q12 := Tropic.Step.one q10
   let q13 := q7 - 0
   let q14 := @Tropic.Basis.mk q10 (nat_lit 19) (@Tropic.fork q10 (nat_lit 3) (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Scale.R.val (ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / Scale.R.val (HX.Obj.dim V)) fun h => q12)
     (Tropic.fork q10 2 (fun h => q13) fun h => q11)) (@Tropic.fork q10 (nat_lit 5) (Tropic.fork q10 4 (fun h => Scale.R.val (ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / Scale.R.val (HX.Obj.dim V)) fun h => Scale.R.val ((ravg fun l =>
     HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V) + Scale.R.val ((ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / HX.Obj.dim V)) (@Tropic.fork q10 (nat_lit 6) (fun (h : ℕ) => @HMul.hMul (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El
     (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val ((ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V + (ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / HX.Obj.dim V))) (@Tropic.fork q10 (nat_lit 7) (fun (h : ℕ) =>
     @Tropic.Op.sub q10 q11 (@HMul.hMul (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val ((ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V + (ravg fun l => HX.Obj.Flag.d (y l)
     (z l) ^ 2) / HX.Obj.dim V)))) (fun h => Tropic.Step.zero q10)))))
   have q15 := Tropic.spot_intro q10 q14 6 (@HMul.hMul (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val ((ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V + (ravg fun l => HX.Obj.Flag.d
     (y l) (z l) ^ 2) / HX.Obj.dim V)) :) 19 rfl rfl
   have q16 := Tropic.spot_intro q10 q14 5 (Scale.R.val ((ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V) + Scale.R.val ((ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / HX.Obj.dim V) :) 19 rfl rfl
   have q17 := Tropic.Op.scaleMul q10 2 (Scale.R.val ((ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V) + Scale.R.val ((ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / HX.Obj.dim V) :) (@HMul.hMul (Obj.El (fixed ℝ)) (Obj.El
     (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val ((ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V + (ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / HX.Obj.dim V)) :) 1 2 rfl (Tropic.Op.castRow q10 2)
   have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ q17)
   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 7 _ 19 rfl rfl) _ _ q15 q11 _ (@Tropic.spot_intro q10 q14 3 q11 19 rfl rfl) (@Tropic.Op.subRow q10 q11 _))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 _ _ (@Tropic.Lin.radd q10 _ _ _ (@Tropic.spot_intro q10 _ 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 0 _ 19 rfl rfl) _ _
     (@Tropic.spot_intro q10 _ 5 _ 19 rfl rfl) rfl) 2) _ q19
   let q23 := Tropic.Step.two q10
   have q24 := Tropic.spot_intro q10 q14 8 (Tropic.Step.zero q10) 19 rfl rfl
   let q31 := Q 502900000
   have q33 := fun (q30 : Tropic.Good q10 false false q31) => @Iff.mp (0 < q31) (¬Tropic.Good q10 true true q31) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q31) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q10 q31 true q30)
   have q34 := Tropic.Step.cmp_link q10 (Scale.v precision) q31 q12 (@And.right _ _ (@QS_cmp _)) q33
   have q48 := Tropic.spot_intro q10 q14 7 (@Tropic.Op.sub q10 q11 (@HMul.hMul (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val ((ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V + (ravg
     fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / HX.Obj.dim V))) :) 19 rfl rfl
   have q49 := @Iff.mp (q7 ≤ Scale.R.val (2 * ((ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V + (ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / HX.Obj.dim V)) :) (@Tropic.Good q10 true true (@Tropic.Op.sub q10 q11 (@HMul.hMul
     (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val ((ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / HX.Obj.dim V + (ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / HX.Obj.dim V)))) :)
     (@Tropic.Op.leSub q10 q11 _) (@Iff.mp _ _ (@RTrop.le G _ _) hi)
   have q52 := @Iff.mp _ (Tropic.Good q10 true false q11) (@RTrop.le G _ _) lo
   have q59 := Tropic.spot_intro q10 q14 0 (Scale.R.val (ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / Scale.R.val (HX.Obj.dim V) :) 19 rfl rfl
   have q60 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v precision) q12 (Scale.R.val (ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / Scale.R.val (HX.Obj.dim V)) :) (@Iff.refl _) hyz
   have q61 := Tropic.checked q10 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl
   have q63 := fun (q1 : ¬AlmostEq 2 q7 0) => have q29 := (fun (q28 : ¬Tropic.Cmp q10 q23 q12 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q35 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q34 :); have q37 := (fun
     (q22 : ¬Tropic.Cmp q10 q23 q13 q11) => have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q14 3 q11 19 rfl rfl) q22 :); have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))
     (Tropic.Lin.ofGood _ _ false q13 true _ _ q24 rfl) (Tropic.Pack.spot (Nat.pow 19 3)) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q14 _ q13 _ (@Tropic.Lin.radd q10 q14 q13 _
     (Tropic.spot_intro q10 q14 2 q13 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 8 _ 19 rfl rfl) q11 _ (@Tropic.spot_intro q10 q14 3 q11 19 rfl rfl) (@Tropic.Op.subRow q10 q11 _))) _ q26 :); (Tropic.Lin.finish q10 q14 false q13 false
     (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q10 q14 2 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.spot (Nat.pow 19 3)))) q27 0 (@Tropic.checked q10 q14 _ 19 rfl rfl) q35 :) :);
     have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q14 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q10 q14 2 q13 19 rfl rfl)
     (Classical.byContradiction q29) q34 (Tropic.Mag.twoMark q10 (Scale.v precision)) :); have q43 := (fun (q21 : (Tropic.Promo q10 true q11 (Scale.R.val (ravg fun l => HX.Obj.Flag.d (x l) (y l) ^ 2) / Scale.R.val (HX.Obj.dim V)) :)) =>
     have q39 := (Tropic.Step.cmp_link _ q23 _ _ (@Tropic.Step.promo_cmp q10 q11 _ _ q21) q38 :); have q41 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.plus q10 q14 _ _ (@Tropic.Mag.weak q10 q14 _ q23 q13 _
     (Tropic.spot_intro q10 q14 2 q13 19 rfl rfl) q11 _ (Tropic.spot_intro q10 q14 3 q11 19 rfl rfl) (Classical.byContradiction q37) q35 (Tropic.Mag.twoMark q10 (Scale.v precision))) _ (@Tropic.Mag.weak q10 q14 _ q23 q11 _
     (Tropic.spot_intro q10 q14 3 q11 19 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 4 _ 19 rfl rfl) (@Tropic.Step.promo_cmp q10 q11 _ _ q21) q38 (Tropic.Mag.twoMark q10 (Scale.v precision)))) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 q14 4 _ 19 rfl rfl) _ _ (Tropic.spot_intro q10 q14 1 q12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hxy) q39 _ q41 (@Tropic.checked q10 q14 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :);
     have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q14 4 _ 19 rfl rfl) q43 :); have q45 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q44 2 :);
     have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q20) _ q45 :); have q54 := (fun (q51 : Tropic.Good q10 true true q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35
     (Tropic.Step.sign_zero _ _ q52 q51) :); have q56 := (fun (q8 : (¬Tropic.Promo q10 true q11 (Scale.R.val (ravg fun l => HX.Obj.Flag.d (y l) (z l) ^ 2) / Scale.R.val (HX.Obj.dim V)) :)) => have q47 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (@Tropic.Lin.ofNotPromo q10 q14 q11 _ _ _ (@Tropic.spot_intro q10 q14 0 _ 19 rfl rfl) q8) 2 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 7))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q48 q49) :); (Tropic.Lin.finish q10 q14 true q11 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro q10 _ 3 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
     (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q50) 0 (@Tropic.checked q10 q14 _ 19 rfl rfl) q54 :) :); have q57 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q56) :); have q58 := (Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.plus q10 q14 _ _ (@Tropic.Mag.weak q10 q14 _ q23 q13 _ (Tropic.spot_intro q10 q14 2 q13 19 rfl rfl) q11 _
     (Tropic.spot_intro q10 q14 3 q11 19 rfl rfl) (Classical.byContradiction q37) q35 (Tropic.Mag.twoMark q10 (Scale.v precision))) _ (@Tropic.Mag.weak q10 q14 _ q23 q11 _ (Tropic.spot_intro q10 q14 3 q11 19 rfl rfl) _ _
     (@Tropic.spot_intro q10 q14 0 _ 19 rfl rfl) q57 q38 (Tropic.Mag.twoMark q10 (Scale.v precision)))) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q10 q14 1 q12 19 rfl rfl) q60
     (Tropic.Step.cmp_link _ q23 _ _ q57 q38) _ q58 q61 :); (Tropic.Mag.finish _ _ q62 :)
   exact Classical.byContradiction q63)

lemma moment_keep (h : ∀ x y, Agree (keys neg A) x y ↔ Agree (keys neg B) (g x) (g y)) :
    P.Moment (g,totalVec neg B) (1,totalVec neg A) (fun z => (z.1-z.2)^2) 0 := by
  obtain ⟨b,q,e,sp,pr⟩ := split_compress h
  refine ⟨_, ?_, fun _ => Stat.dist⟩
  refine ⟨by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (legal_raw c (g, totalVec neg B) J) ‹Plot x›)) (Plot.app (legal_raw c
               (1, totalVec neg A) J) ‹Plot x›)),0,?_,by simp⟩
  simp only [raw,e,relay_one]
  apply chain P.dim_pos (y := fun l => c.flag (vector (totalVec neg B)) (relay (sew b) l))
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (c.legal J) (legal_auto (vector (totalVec neg B)) J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2)
      (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv
      (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes))
      (Lane Keys lanes)) (relay (q * sew b))) J) ‹Plot x›))) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (c.legal J) (legal_auto (vector (totalVec neg B)) J)) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay (sew b))) J) ‹Plot x›))) (by exact fun I => Plot.app (c.legal I) (legal_auto (vector
      (totalVec neg A)) I))
  · have eq (l : Path) : relay (q * sew b) l = relay q (relay (sew b) l) := by (suffices qqq0 : ∀ (capture : ℕ) (capture_1 : Window) (b : ↥capture_1 ≃ ↥capture_1) (q : (↥capture_1 → Bool) ≃ (↥capture_1 → Bool))
                                                                                  (l : Fin capture → (↥capture_1 → Bool) × Bool), DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr (Equiv.trans (Equiv.arrowCongr b
                                                                                  (Equiv.refl Bool)) q) (Equiv.refl Bool))) l = DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr q (Equiv.refl Bool))) (DFunLike.coe
                                                                                  (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr (Equiv.arrowCongr b (Equiv.refl Bool)) (Equiv.refl Bool))) l) from (by
                                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                                   let qq6 := GermKit.U.standard Type
                                                                                   let qq18 := Packet Keys
                                                                                   let qq41 := Lane Keys lanes
                                                                                   let qq42 := q * sew b
                                                                                   let qq65 := HEquiv qq41 qq41
                                                                                   let qq69 := HEquiv.eval (relay (sew b)) l
                                                                                   have qq72 := @HEquiv.eval._proof_1 qq41 qq41 (relay (sew b)) l
                                                                                   have qq91 := fun (qq1 : ShelfModel.Stage) => have qq89 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (SlackN 690000000) qq2) => have qq87 := (fun
                                                                                     (qq4 : ShelfModel.Sample → Window) (qq5 : Rep qq1 payload qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ qq4
                                                                                     (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (@Transfer.Prog.rep_readType qq1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2)
                                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, qq4 i⟩) qq7 :);
                                                                                     have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ Keys _ (fun i => ↥(qq4 i)) (@Transfer.Prog.models_empty qq1) qq8 :);
                                                                                     have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ Keys _ (fun i => ↥(qq4 i)) qq9 qq8 :); have qq11 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                     ρ.1.2 ≃ ρ.2) _ _ qq10 :); have qq85 := (fun (qq12 : Reidx qq1) (qq13 : (i : ShelfModel.Sample) → ↥(qq4 (qq12.run i)) ≃ ↥(qq4 (qq12.run i)))
                                                                                     (qq14 : Rep qq12.stage b qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ Keys _ (fun i => ↥(qq4 (qq12.run i)))
                                                                                     (@Transfer.Prog.models_empty qq12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                     (@Transfer.Prog.models_empty qq12.stage) (@Rep.reidx qq1 _ _ _ qq4 qq5 qq12))) :); have qq16 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ Bit _
                                                                                     (fun i => Bool) qq15 (@Transfer.tr_std qq12.stage Type Bool) :); have qq17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq16 :);
                                                                                     have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq18 _ (fun i => ↥(qq4 (qq12.run i)) → Bool)
                                                                                     (@Transfer.Prog.models_empty qq12.stage) qq17 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq18 _ (fun i => ↥(qq4
                                                                                     (qq12.run i)) → Bool) qq19 qq17 :); have qq21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq20 :); have qq84 := (fun
                                                                                     (qq22 : Reidx qq12.stage) (qq23 : (i : ShelfModel.Sample) → (↥(qq4 (qq12.run (qq22.run i))) → Bool) ≃ (↥(qq4 (qq12.run (qq22.run i))) → Bool))
                                                                                     (qq24 : Rep qq22.stage q qq23) => have qq25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => qq2 (qq12.run (qq22.run i)))
                                                                                     (@Transfer.Prog.models_empty qq22.stage) (Rep.reidx (Rep.reidx qq3 qq12) qq22) :); have qq26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                     Fin ρ.2) _ _ qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (HFin lanes) _ (fun i => Fin (qq2 (qq12.run (qq22.run i))))
                                                                                     (@Transfer.Prog.models_empty qq22.stage) qq26 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => qq4
                                                                                     (qq12.run (qq22.run i))) (@Transfer.Prog.models_empty qq22.stage) (Rep.reidx (Rep.reidx qq5 qq12) qq22) :);
                                                                                     have qq29 := (@Transfer.Prog.rep_readType qq22.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
                                                                                     (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, qq4 (qq12.run (qq22.run i))⟩) qq28 :); have qq30 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => Type) qq6 _ Keys _ (fun i => ↥(qq4 (qq12.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq29 :);
                                                                                     have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ Bit _ (fun i => Bool) qq30 (@Transfer.tr_std qq22.stage Type Bool) :);
                                                                                     have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq18 _
                                                                                     (fun i => ↥(qq4 (qq12.run (qq22.run i))) → Bool) (@Transfer.Prog.models_empty qq22.stage) qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                     Type) qq6 _ Bit _ (fun i => Bool) qq33 (@Transfer.tr_std qq22.stage Type Bool) :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                     ρ.1.2 × ρ.2) _ _ qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (ProdObj qq18 Bit) _ (fun i => (↥(qq4 (qq12.run
                                                                                     (qq22.run i))) → Bool) × Bool) qq27 qq35 :); have qq37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq36 :); have qq83 := (fun
                                                                                     (qq38 : Reidx qq22.stage) (qq39 : (i : ShelfModel.Sample) → Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool) × Bool) (qq40 : Rep qq38.stage l qq39) => have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (HFin lanes) _ (fun i =>
                                                                                     Fin (qq2 (qq12.run (qq22.run (qq38.run i))))) (@Transfer.Prog.models_empty qq38.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                                     (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq38.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq12) qq22) qq38))) :);
                                                                                     have qq44 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ Keys _ (fun i => ↥(qq4 (qq12.run (qq22.run (qq38.run i)))))
                                                                                     (@Transfer.Prog.models_empty qq38.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                     (@Transfer.Prog.models_empty qq38.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq5 qq12) qq22) qq38))) :); have qq45 := (Transfer.Prog.models_push _
                                                                                     (fun ρ => Type) qq6 _ Bit _ (fun i => Bool) qq44 (@Transfer.tr_std qq38.stage Type Bool) :); have qq46 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                     ρ.1.2 → ρ.2) _ _ qq45 :); have qq47 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq18 _ (fun i => ↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool) (@Transfer.Prog.models_empty qq38.stage) qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ Bit _ (fun i =>
                                                                                     Bool) qq47 (@Transfer.tr_std qq38.stage Type Bool) :); have qq49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq48 :);
                                                                                     have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ (ProdObj qq18 Bit) _ (fun i => (↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool) × Bool) qq43 qq49 :); have qq51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq50 :);
                                                                                     have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq41 _ (fun i => Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool) × Bool) (@Transfer.Prog.models_empty qq38.stage) qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq41 _
                                                                                     (fun i => Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run (qq38.run i)))) → Bool) × Bool) qq52 qq51 :); have qq54 := (Rep.reidx
                                                                                     (Rep.reidx (Rep.reidx qq3 qq12) qq22) qq38 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => qq2 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) (@Transfer.Prog.models_empty qq38.stage) qq54 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ Keys _ (fun i => ↥(qq4
                                                                                     (qq12.run (qq22.run (qq38.run i))))) qq55 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                     (@Transfer.Prog.models_empty qq38.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq5 qq12) qq22) qq38))) :);
                                                                                     have qq57 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 Keys b) _ (@Transfer.Prog.models_push _ _ _ _ _ b _ _ qq44 (@Rep.reidx _ _ _ b _
                                                                                     (@Rep.reidx _ _ _ b qq13 qq14 qq22) qq38)) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq18 _ (fun i => ↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool) qq47 qq46 :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => Type) qq6 _ qq18 _ (fun i => ↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool) qq58 qq46 :); have qq60 := (@Transfer.Prog.models_push qq38.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
                                                                                     ρ.1.1.2 ≃ ρ.1.2) (HEquiv qq18 qq18) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) qq6 (Transfer.Prog.push
                                                                                     ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq6 Transfer.Prog.empty qq18) qq18) qq18) (sew b) (fun i =>
                                                                                     ⟨⟨⟨PUnit.unit, ↥(qq4 (qq12.run (qq22.run (qq38.run i)))) → Bool⟩, ↥(qq4 (qq12.run (qq22.run (qq38.run i)))) → Bool⟩, ↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool⟩) (fun i => Equiv.arrowCongr (qq13 (qq22.run (qq38.run i))) (Equiv.refl Bool)) qq59 qq57 :);
                                                                                     have qq61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv qq18 qq18) _ q _ (fun i => qq23 (qq38.run i)) qq60
                                                                                     (@Rep.reidx _ _ _ q qq23 qq24 qq38) :); have qq62 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 qq18 qq18 qq18 (sew b) q) _ qq61 :);
                                                                                     have qq63 := (@Transfer.Prog.models_push qq38.stage ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm qq18)
                                                                                     (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) qq6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) qq42
                                                                                     (fun i => ⟨⟨PUnit.unit, qq2 (qq12.run (qq22.run (qq38.run i)))⟩, ↥(qq4 (qq12.run (qq22.run (qq38.run i))))⟩) (fun i => Equiv.trans (Equiv.arrowCongr (qq13
                                                                                     (qq22.run (qq38.run i))) (Equiv.refl Bool)) (qq23 (qq38.run i))) qq56 qq62 :); have qq64 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                     (@relay._proof_1 Keys lanes qq42) _ qq63 :); have qq66 := (@Transfer.Prog.models_push qq38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                                     ρ.1.2 ≃ ρ.2) qq65 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                     Type) qq6 Transfer.Prog.empty qq41) qq41) (relay qq42) (fun i => ⟨⟨PUnit.unit, Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool) × Bool⟩, Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run (qq38.run i)))) → Bool) × Bool⟩) (fun i =>
                                                                                     Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq12.run (qq22.run (qq38.run i)))))) (Equiv.prodCongr (Equiv.trans (Equiv.arrowCongr (qq13 (qq22.run (qq38.run i)))
                                                                                     (Equiv.refl Bool)) (qq23 (qq38.run i))) (Equiv.refl Bool))) qq53 qq64 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                     ρ.1.1.2) qq41 _ l _ qq39 qq66 qq40 :); have qq68 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 qq41 qq41 (relay qq42) l) _ qq67 :);
                                                                                     have qq70 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq56
                                                                                     (@Rep.reidx _ _ _ q qq23 qq24 qq38)) :); have qq71 := (@Transfer.Prog.models_push qq38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                                     ρ.1.2 ≃ ρ.2) qq65 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                     Type) qq6 Transfer.Prog.empty qq41) qq41) (relay q) (fun i => ⟨⟨PUnit.unit, Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool) × Bool⟩, Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run (qq38.run i)))) → Bool) × Bool⟩) (fun i =>
                                                                                     Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq12.run (qq22.run (qq38.run i)))))) (Equiv.prodCongr (qq23 (qq38.run i)) (Equiv.refl Bool))) qq53 qq70 :);
                                                                                     have qq73 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes (sew b)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq56 qq57) :);
                                                                                     have qq74 := (@Transfer.Prog.models_push qq38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) qq65 (Transfer.Prog.push
                                                                                     ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq6 Transfer.Prog.empty qq41) qq41) (relay (sew b)) (fun i =>
                                                                                     ⟨⟨PUnit.unit, Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run (qq38.run i)))) → Bool) × Bool⟩, Fin (qq2 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run (qq38.run i)))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq12.run (qq22.run
                                                                                     (qq38.run i)))))) (Equiv.prodCongr (Equiv.arrowCongr (qq13 (qq22.run (qq38.run i))) (Equiv.refl Bool)) (Equiv.refl Bool))) qq53 qq73 :);
                                                                                     have qq75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq41 _ l _ qq39 qq74 qq40 :); have qq76 := (@Transfer.Prog.models_push qq38.stage
                                                                                     ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) qq41 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                                     ρ.1.2 ≃ ρ.2) qq65 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                                     Type) qq6 Transfer.Prog.empty qq41) qq41) (relay q)) qq69 (fun i => ⟨⟨⟨PUnit.unit, Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run
                                                                                     (qq22.run (qq38.run i)))) → Bool) × Bool⟩, Fin (qq2 (qq12.run (qq22.run (qq38.run i)))) → (↥(qq4 (qq12.run (qq22.run
                                                                                     (qq38.run i)))) → Bool) × Bool⟩, Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq12.run (qq22.run (qq38.run i)))))) (Equiv.prodCongr (qq23 (qq38.run i))
                                                                                     (Equiv.refl Bool))⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq12.run (qq22.run (qq38.run i)))))) (Equiv.prodCongr
                                                                                     (Equiv.arrowCongr (qq13 (qq22.run (qq38.run i))) (Equiv.refl Bool)) (Equiv.refl Bool))) (qq39 i)) qq71 (Transfer.Prog.rep_read _ _ _ _ _ qq72 _ qq75) :);
                                                                                     have qq77 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 qq41 qq41 (relay q) qq69) _ qq76 :); have qq78 := (Transfer.tr_eq _ _ (HEquiv.eval
                                                                                     (relay qq42) l) (HEquiv.eval (relay q) qq69) _ _ qq68 qq77 :); have qq81 := (fun (qq79 : ShelfModel.Sample) => qqq0 (qq2 (qq12.run (qq22.run
                                                                                     (qq38.run qq79)))) (qq4 (qq12.run (qq22.run (qq38.run qq79)))) (qq13 (qq22.run (qq38.run qq79))) (qq23 (qq38.run qq79)) (qq39 qq79) :);
                                                                                     (Transfer.doneBase qq38.stage _ (Transfer.finish _ _ qq78 qq81) :) :); (Transfer.discharge _ _ Path _ _ qq37 qq83 :) :);
                                                                                     (Transfer.discharge _ _ GroupOnly _ _ qq21 qq84 :) :); (Transfer.discharge _ _ (HPerm Keys) _ _ qq11 qq85 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                                     (@Transfer.tr_std qq1 Type Window) qq87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq89 :)
                                                                                   exact Transfer.doneClose _ _ qq91); clear b q e sp pr l; intro capture capture b q l); rfl
    simp_rw [eq]
    rw [ravg_relay (f := fun l =>
      (c.flag (vector (totalVec neg B)) (relay q l)).d (c.flag (vector (totalVec neg B)) l) ^ 2)
      (by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_d J) (legal_auto V J)) (Plot.app (Plot.app (c.legal J) (legal_auto (vector (totalVec neg B)) J))
        (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))
        (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay q)) J) ‹Plot x›)))) (Plot.app (Plot.app (c.legal J) (legal_auto
        (vector (totalVec neg B)) J)) ‹Plot x›))), vector_total]
    cases neg
    · exact c.keep_pos _ _ (full_mem _) pr
    · rw [subset_opp] at pr
      exact c.keep_neg _ _ (full_mem _) pr
  · rw [← sp]
    exact c.cov (vector_mod _) _

lemma panel_keep (h : ∀ x y, Agree (keys neg A) x y ↔ Agree (keys neg B) (g x) (g y))
    {x y : ℝ} (xy : x < y) :
    P.panel (1,totalVec neg B,y) ≤ ρ g (P.panel (1,totalVec neg A,x)) := by
  rw [← P.rotate g]
  apply (ρ g).toOrderIso.monotone
  have w := ((P.moment_rect _ _ y x).smul ((y-x)^2)).mono (P.moment_keep h) (fun z => by
    simp only [Pi.smul_apply,Set.indicator,smul_eq_mul]
    split
    · next hz =>
      simp only [Pi.one_apply,mul_one]
      have hy : y ≤ z.1 := hz.1
      have hx : z.2 < x := hz.2
      gcongr
    · simp only [mul_zero]; positivity)
  exact gap_eq_zero.mp ((nonpos_of_mul_nonpos_right w (by positivity)).antisymm (gap_nonneg _ _))

end Panels
end OAI.NumberTheory.ShaFiniteness.Pod
