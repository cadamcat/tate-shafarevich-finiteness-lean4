-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Port
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.RankCircuits.Flags.Via

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open Flag
variable {X : C.Obj} {f : X ⟶ₕ V} {F H : X.Flag}

theorem feed_within (f : X ⟶ₕ V) (h : F.Within 0 1) : (F.feed f 0).Within 0 1 where
  low t := by simp [cut_zero,t]
  high t := by simp [h.high t,cut_zero,not_le.mpr (zero_lt_one.trans t)]

theorem feed_moment (mono : f.Injective) (h : F.Within 0 1) (U : X.Sub) :
    (F.feed f 0).moment (f.image U) = F.moment U := by
  unfold moment
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), Sub.dim (Hom.image f U ⊓ (feed F f 0).cut t) - Sub.dim (Hom.image f U ⊓ cut 0 t) = Sub.dim (U ⊓ F.cut t) - Sub.dim (U ⊓ cut 0 t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := fun (q1 : Probe) => have q10 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Sub V) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q2 :);
        have q7 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C V) (Hom.image f U) q2 :); have q8 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q2) q6) q7 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q2) q6) (Plot.app q8 q5) :) :);
        (@plot_fun q1 (fun i => Obj.Sub V) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim
           (Hom.image f U ⊓ b)) q10 :)
      have q13 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer (feed F f 0) _ q12)
      have q25 := fun (q14 : Probe) => have q23 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q14.obj)) (q17 : NSA.Obj.El q15.obj → Obj.Sub X) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q15 :);
        have q20 := (@legal_auto _ _ _ (@Sub.instAllLegal G kx C X) U q15 :); have q21 := (Plot.app (Plot.app (@Sub.legal_inf G kx C q15) q19) q20 :); (Plot.app (Plot.app (@Sub.legal_dim G kx C q15) q19) (Plot.app q21 q18) :) :);
        (@plot_fun q14 (fun i => Obj.Sub X) (fun i x => Scale.R G) C.zoneSpace (Space.witness (internalSpace Dyn)) (fun i => Sub.instLawZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Sub.dim (U ⊓ b)) q23 :)
      have q28 := fun (q26 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q26 ((density (feed F f 0) (fun b => Sub.dim (Hom.image f U ⊓ b)) q12).val q26) ((density F (fun b => Sub.dim (U ⊓ b)) q25).val q26)) (q0 q26)
      exact Eq.mpr (id (congr q13 (lift_layer F _ q25))) (Piece.Layer.both q28)); intro t)
  simp only [cut_feed,cut_zero]
  split
  · simp [h.low ‹_›]
  · rw [sup_bot_eq,←f.image_inf_preimage,mono.preimage_image,mono.dim_image]; simp

theorem feed_pair (mono : f.Injective) (h : F.Within 0 1) (k : H.Within 0 1) :
    (F.feed f 0).pair (H.feed f 0) = F.pair H := by
  unfold pair
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), moment (feed H f 0) ((feed F f 0).cut t) - moment (feed H f 0) (cut 0 t) = moment H (F.cut t) - moment H (cut 0 t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q5 := fun (q1 : Probe) => have q2 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q3 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) (feed H f 0) q1 :); (Plot.app (Plot.app (@legal_moment G kx C q1) q2) q3 :)
      have q6 := @congrArg _ (Scale.R G → Prop) _ _ Eq (lift_layer (feed F f 0) _ q5)
      have q11 := fun (q7 : Probe) => have q8 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) X q7 :); have q9 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C X) H q7 :); (Plot.app (Plot.app (@legal_moment G kx C q7) q8) q9 :)
      have q14 := fun (q12 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal Eq q12 ((density (feed F f 0) (moment (feed H f 0)) q5).val q12) ((density F (moment H) q11).val q12)) (q0 q12)
      exact Eq.mpr (id (congr q6 (lift_layer F _ q11))) (Piece.Layer.both q14)); intro t)
  simp only [cut_feed,cut_zero]
  split
  · simp [h.low ‹_›]
  · simp [feed_moment mono k]

theorem feed_sq (mono : f.Injective) (h : F.Within 0 1) (k : H.Within 0 1) :
    (F.feed f 0).d (H.feed f 0)^2 = F.d H^2 := by
  rw [d_sq_pair,d_sq_pair,feed_pair mono h h,feed_pair mono k k,feed_pair mono h k]

def Embeds (X V : C.Obj) := ∃ f : X ⟶ₕ V, f.Injective

theorem Embeds.trans {Y : C.Obj} (a : Embeds X Y) (b : Embeds Y V) : Embeds X V :=
  let ⟨_,h⟩ := a; let ⟨_,k⟩ := b; ⟨_,k.comp h⟩

theorem Embeds.dim (a : Embeds X V) : X.dim ≤ V.dim :=
  let ⟨f,h⟩ := a; h.rank ▸ f.rank_le_right

variable {d : G.R} {I J : NSA.Obj.{0}}
variable [Testable I] [Testable J] [Nonempty I] [Nonempty J]

theorem Embeds.vol (a : Embeds X V) (m : V.dim ≼ₐ[d] 1) : X.dim ≼ₐ[d] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @Scale.instIsStrictOrderedRingR G
   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Obj.dim X) (Tropic.fork q4 2 (fun h => Obj.dim V) fun h => Tropic.Op.sub q4 (Obj.dim X) (Obj.dim V)) }) 2
     (Obj.dim V) 7 rfl rfl
   have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Obj.dim X) (Tropic.fork q4 2 (fun h => Obj.dim V) fun h => Tropic.Op.sub q4 (Obj.dim X) (Obj.dim V)) }) 3 (Tropic.Op.sub q4
     (Obj.dim X) (Obj.dim V)) 7 rfl rfl
   have q11 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Obj.dim X) (Obj.dim V))) (Tropic.Op.leSub q4 (Obj.dim X) (Obj.dim V)) (dim a)
   have q12 := Tropic.Lin.ofGood _ _ _ (Obj.dim X) _ _ _ q10 q11
   have q22 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Obj.dim X) (Tropic.fork q4 2 (fun h => Obj.dim V) fun h => Tropic.Op.sub q4 (Obj.dim X) (Obj.dim V)) }) 0 q5 7 rfl rfl
   have q25 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Obj.dim X) (Tropic.fork q4 2 (fun h => Obj.dim V) fun h => Tropic.Op.sub q4 (Obj.dim X) (Obj.dim V)) }) 1
     (Obj.dim X) 7 rfl rfl
   have q26 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Obj.dim X) (Tropic.fork q4 2 (fun h => Obj.dim V) fun h => Tropic.Op.sub q4 (Obj.dim X) (Obj.dim V)) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q28 := fun (q1 : ¬Grow d (Obj.dim X) 1) => have q17 := (fun (q15 : Tropic.Good q4 true true (Obj.dim X)) => have q16 := (Tropic.Step.sign_zero q4 (Obj.dim X) (@dim_nonneg G kx C X) q15 :); (Tropic.Step.cmp_z q4 d
     (Obj.dim X) q5 q1 q16 :) :); have q19 := (fun (q8 : ¬Tropic.Promo q4 true (Obj.dim X) (Obj.dim V)) => have q13 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q9 q8)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q12 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _
     (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q13 :); (Tropic.Lin.finish q4
     ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => Obj.dim X) (Tropic.fork q4 2 (fun h => Obj.dim V) fun h => Tropic.Op.sub q4 (Obj.dim X) (Obj.dim V)) }) true (Obj.dim X) true (Tropic.Pack.spot
     (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) q14 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q17 :) :); have q20 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q19) :); have q21 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q20 (Tropic.Step.cmp_z q4 d (Obj.dim X) q5 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q22 m q21
     (Tropic.Mag.rootMark q4 d) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q4 _ d _ _ _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ _ q9 q20 (Tropic.Step.cmp_z q4 d (Obj.dim X) q5 q1) (@Tropic.Mag.twoMark q4 d)) :);
     have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q25 q1 q7 _ q24 q26 :); (Tropic.Mag.finish _ _ q27 :)
   exact Classical.byContradiction q28)

/-- Expansion restricts to an embedded object (extend flags by zero
outside, preserving distance). -/
theorem Expands.base {p : Net I J} (e : Expands d V p) (a : Embeds X V) : Expands d X p := by
  obtain ⟨f,h⟩ := a
  intro F l v
  simpa only [variance,edge,feed_sq h (v _) (v _)] using
    e (fun i => (F i).feed f 0) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_feed J) (legal_auto X J)) (legal_auto V J)) (Plot.app (l J) ‹Plot x›)) (legal_auto f J)) (legal_auto 0 J))
      (fun i => feed_within f (v i))

end OAI.NumberTheory.EllipticRank.SAM
