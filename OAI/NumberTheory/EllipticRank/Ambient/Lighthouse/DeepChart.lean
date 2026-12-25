-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.DepthChart
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.ChannelBuoy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
open Filter
variable [PrismAPI] (z : Run) {p : HPrime}

section
variable {I : NSA.Obj.{0}} [HFinite I] (mi : z.G.Mod (z.cfg.multiple I))
    {R : z.feed.sig.Wire} (M : z.H.Zone R)
    (hot : z.cfg.Land p I → z.H.Zone R)
    (color : ∀ {o}, z.H.Pin o R → ∀ ω : z.Dot p o, z.cfg.vec ω.cell I)
    (under : ∀ X, hot X ≤ M)
    (vol : ∀ X, z.cfg.sea ≤ X →
      ((hot X).dim/z.base.unit).val =ₐ[z.G.v] z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth))
    (truth : ∀ {o} {i : z.H.Pin o R}, i ∈ₕ M → ∀ {X}, z.cfg.sea ≤ X →
      (i ∈ₕ hot X ↔ ∀ᶠ ω in z.sonar p o, color i ω ∈ₗ X))
include mi under vol truth

private lemma sound_through (hp : z.cfg.Has p) {o} {i : z.H.Pin o R}
    (m : i ∈ₕ M) {X} (h : z.cfg.sea ≤ X) :
    i ∈ₕ hot X ↔ ∀ᶠ ω in z.deep p o, color i ω ∈ₗ X := by
  refine ⟨fun e => ((truth m h).mp e).filter_mono (z.deep_sonar ..),?_⟩
  rintro ⟨f,d,seen⟩
  let Y := z.cfg.widen X f
  have l : X ≤ Y := z.cfg.le_widen ..
  have h' := h.trans l

  have eq : hot X = hot Y := by
    apply Zone.eq_of_le_of_dim_ge
    · intro _ _ k
      have a := under X k
      exact (truth a h').mpr (((truth a h).mp k).mono (fun _ b => b.mono l))
    · apply (div_le_div_iff_of_pos_right z.unit_pos).mp
      have b : z.cfg.vol z.cfg.sea (Y ⊓ z.cfg.earth) ≤ₐ[z.G.v]
          z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) := z.cfg.dry_widen hp mi d X
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       let q2 := (base z).G
       let q3 := Chassis.unit (base z)
       let q4 := Zone.dim (hot Y) / q3
       let q5 := Zone.dim (hot X) / q3
       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
       let q9 := Tropic.Op.sub q8 (Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3) (Scale.R.val (Zone.dim (hot X)) / Scale.R.val q3)
       let q10 := Params.vol (cfg z) (Params.sea (cfg z)) (Y ⊓ Params.earth (cfg z))
       let q11 := Params.vol (cfg z) (Params.sea (cfg z)) (X ⊓ Params.earth (cfg z))
       let q12 := Tropic.Step.one q8
       let q13 := Scale.R.val (Zone.dim (hot X) / q3) - q11
       let q14 := Scale.R.val (Zone.dim (hot Y) / q3) - q10
       have q15 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 2 q9 21 rfl rfl
       have q16 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 3 (Scale.R.val (Zone.dim (hot X)) / Scale.R.val q3) 21 rfl rfl
       have q17 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 4 (Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3) 21 rfl rfl
       have q18 := Tropic.Op.subRow q8 (Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3) (Scale.R.val (Zone.dim (hot X)) / Scale.R.val q3)
       have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18)
       have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 _ q13 _ (@Tropic.spot_intro q8 _ 5 q13 21 rfl rfl) q11 _ (@Tropic.spot_intro q8 _ 6 q11 21 rfl rfl) _ _ q16 (@Tropic.Op.subRow q8 _ q11))
       have q21 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 9 (q10 - q11) 21 rfl rfl
       have q22 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 6 q11 21 rfl rfl
       have q23 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 8 q10 21 rfl rfl
       have q24 := Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 (Tropic.Op.subRow q8 q10 q11)
       have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 10 _ 21 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q8 _ 0 _ 21 rfl rfl) (@Tropic.Op.subRow q8 _ _))
       have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 _ q14 _ (@Tropic.spot_intro q8 _ 7 q14 21 rfl rfl) q10 _ (@Tropic.spot_intro q8 _ 8 q10 21 rfl rfl) _ _ q17 (@Tropic.Op.subRow q8 _ q10)) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
       have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ q26
       let q29 := Scale.v q2
       have q30 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q12 q13) (@Iff.refl _) (vol _ h)
       let q32 := Scale.R.val q4
       let q33 := Scale.R.val q5
       let q36 := Tropic.Step.two q8
       let q47 := Q 300000000
       have q49 := fun (q46 : Tropic.Good q8 false false q47) => @Iff.mp (0 < q47) (¬Tropic.Good q8 true true q47) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q47) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q47 true q46)
       have q50 := Tropic.Step.cmp_link q8 (Scale.v (base z).r) q47 q12 (@And.right _ _ (@QS_cmp _)) q49
       have q55 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 5 q13 21 rfl rfl
       have q58 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q12 q14) (@Iff.refl _) (vol _ h')
       have q62 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 7 q14 21 rfl rfl
       have q63 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 0 (max (q10 - q11) 0) 21 rfl rfl
       have q64 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 10 (Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)) 21 rfl rfl
       have q65 := Tropic.Op.maxX q8 (q10 - q11) (Tropic.Step.zero q8)
       have q74 := Tropic.spot_intro q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                             (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) 1 q12 21 rfl rfl
       have q75 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q12 (max (q10 - q11) 0)) (@Iff.refl _) b
       have q77 := Tropic.checked q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9) (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim
                                          (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14))
         (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9 (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
       have q79 := fun (q1 : ¬q4 ≤ q5) => have q35 := (fun (q31 : Tropic.Good q8 false false q9) => have q34 := (@Iff.mpr (q32 ≤ q33) (Tropic.Good q8 true true q9) (@Tropic.Op.leSub q8 _ _) (Tropic.Step.of_zero _ _ true q31) :); (q1
         (Iff.mpr (@RTrop.le q2 q4 q5) q34) :) :); have q42 := (fun (q39 : q32 = q33) => have q40 := (@Iff.mp (q32 = q33) (Tropic.Good q8 false false q9) (@Tropic.Op.eqSub q8 _ _) q39 :); have q41 := (@Iff.mpr (q32 ≤ q33)
         (Tropic.Good q8 true true q9) (@Tropic.Op.leSub q8 _ _) (Tropic.Step.of_zero _ _ true q40) :); (q1 (Iff.mpr (@RTrop.le q2 q4 q5) q41) :) :); have q43 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2 q4 q5) (Iff.mpr (@Iff.refl _) q42) :);
         have q45 := (fun (q38 : ¬Tropic.Cmp q8 q29 q12 q9) => @Iff.mp _ (¬¬Grow q29 1 (q32 - q33)) (@Iff.refl _) q43 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _
         (@Tropic.spot_intro q8 _ 1 q12 21 rfl rfl) _ _ q15 (Classical.byContradiction q45) q50 (Tropic.Mag.rootMark q8 q29) :); have q54 := (fun (q28 : Tropic.Promo q8 false q9 q13) => have q37 := (Tropic.Step.cmp_link _ q36 _ _
         (Tropic.Step.promo_cmp _ _ _ _ q28) q35 :); have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.weak q8 _ q29 q36 q9 _ q15 q13 _ (@Tropic.spot_intro q8 _ 5 q13 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q28) q35
         (@Tropic.Mag.twoMark q8 q29)) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 5 q13 21 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 1 q12 21 rfl rfl) q30 q37 _ q52 (@Tropic.checked q8 _ _ 21 rfl rfl) :);
         (Tropic.Mag.finish _ _ q53 :) :); have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q27) (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q55 q54) :); have q61 := (fun
         (q57 : Tropic.Promo q8 true q9 q14) => have q59 := (Tropic.Step.cmp_link _ q36 _ _ (Tropic.Step.promo_cmp _ _ _ _ q57) q35 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 7 q14 21 rfl rfl) _ _
         (@Tropic.spot_intro q8 _ 1 q12 21 rfl rfl) q58 q59 _ (@Tropic.Mag.plus q8 _ q29 _ q51 _ (@Tropic.Mag.weak q8 _ q29 q36 q9 _ q15 q14 _ (@Tropic.spot_intro q8 _ 7 q14 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q57) q35
         (@Tropic.Mag.twoMark q8 q29))) (@Tropic.checked q8 _ _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q70 := (fun (q68 : Tropic.Good q8 true true q9) => q1 (@Iff.mpr _ _ (@RTrop.le q2 q4 q5) (@Iff.mpr _ _
         (@Tropic.Op.leSub q8 _ _) q68)) :); have q72 := (fun (q6 : ¬Tropic.Promo q8 true q9 (max (q10 - q11) 0)) => have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))
         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q63 q6) (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q64 q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))
         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q62 q61) _ q66 :); (Tropic.Lin.finish q8 ({ base := 21, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => max (q10 - q11) 0) fun h => q12) (Tropic.fork q8 2 (fun h => q9)
                                                                                          (Tropic.fork q8 3 (fun h => Scale.R.val (Zone.dim (hot X)) / Scale.R.val q3) fun h => Scale.R.val (Zone.dim (hot Y)) / Scale.R.val q3)))
                                                                                          (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => q13) (Tropic.fork q8 6 (fun h => q11) fun h => q14)) (Tropic.fork q8 8 (fun h => q10) (Tropic.fork q8 9
         (fun h => q10 - q11) fun h => Tropic.Op.sub q8 (max (q10 - q11) 0) (q10 - q11)))) }) true q9 true (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q8 _ 2 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
         (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))))))
         (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.spot (Nat.pow 21 10)))))
         (Tropic.Lin.plus _ _ _ _ _ q56 _ q67) 0 (@Tropic.checked q8 _ _ 21 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72) :); have q76 := (Tropic.Mag.plus _ _ _ _ q51 _
         (@Tropic.Mag.weak q8 _ q29 q36 q9 _ q15 _ _ q63 q73 q35 (@Tropic.Mag.twoMark q8 q29)) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q74 q75 (Tropic.Step.cmp_link _ q36 _ _ q73 q35) _ q76 q77 :);
         (Tropic.Mag.finish _ _ q78 :)
       exact Classical.byContradiction q79)
  rw [eq,truth m h']
  exact seen.mono (fun _ => z.cfg.holds_widen)

end

variable [z.toPlayhouse.OffBook] [z.Starry] [Spectrum.WAPI]
    (g : Provisions z.p) (hp : z.cfg.Has p) {o : Obs z.G} {i j : z.Bit o}
include g hp

lemma deep_raft (m : i ∈ₕ z.fleet p)
    {X : z.cfg.soil p} (h : z.cfg.sea ≤ X) :
    i ∈ₕ z.raft X ↔
      ∀ᶠ ω in z.deep p o, ω.color i ∈ₗ X :=
  z.sound_through z.cfg.modL _ z.raft (fun i ω => ω.color i) z.raft_le
    (fun _ => z.raft_dim g hp) (fun n => z.sonar_raft hp n) hp m h

lemma deep_raft₂ (m : i ∈ₕ z.fleet p) (n : j ∈ₕ z.fleet p)
    {X : z.cfg.ground p} (h : z.cfg.sea ≤ X) :
    i.pair j ∈ₕ z.raft₂ X ↔
      ∀ᶠ ω in z.deep p o, z.cfg.zip (ω.color i) (ω.color j) ∈ₗ X := by
  have a : i.pair j ∈ₕ (z.fleet p).prod (z.fleet p) := by simp [m,n]
  have s := z.sound_through z.cfg.modTwin _ z.raft₂
    (fun k ω => z.cfg.zip (ω.color k.fst) (ω.color k.snd)) z.raft₂_le
    (fun _ => z.raft₂_dim g hp) (by
      intro _ k mk Y l
      obtain ⟨x,y⟩ := Zone.mem_prod.mp mk
      simpa using z.sonar_raft₂ hp x y l)
    hp a h
  simpa using s

end Run

end OAI.NumberTheory.EllipticRank.Casting
