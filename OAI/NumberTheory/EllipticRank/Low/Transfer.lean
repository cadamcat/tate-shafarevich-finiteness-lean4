-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Result
public import OAI.NumberTheory.EllipticRank.Low.PassTravel
public import OAI.NumberTheory.EllipticRank.Low.PassFocus
public import OAI.NumberTheory.EllipticRank.Low.PassSlot
public import OAI.NumberTheory.EllipticRank.Low.PassField

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square
set_option synthInstance.maxSize 4096

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F

theorem pages [Pages z] (crew : Crew o.out) : Pages o.out where
  toSectionPage := F.getSectionPage crew
  toColdPage := F.getColdPage
  toFlightPage := F.getFlightPage
  toHotPage := F.getHotPage crew
  toTrayPage := F.getTrayPage
  toEdgePage := F.getEdgePage
  toMaskPage := F.getMaskPage
  toDigitPage := F.getDigitPage
  toLensPage := F.getLensPage

theorem total (h : Total z) : Total o.out where
  ey₂_all s p := by (set_option backward.isDefEq.respectTransparency false in
                     have q1 := @Rules.epi _ _ _ _ _ _ _ _ (Sheets.V₂ (KitParts.out o).toSheets (Params.floorWide (KitParts.out o).toParams) p) _ _ _ _ _ (Plates.ey₂ (KitParts.out o) s p (Params.floorWide (KitParts.out o).toParams))
                       (@ey₂ z ρ o F s p (Params.floorWide z.toParams))
                     exact Sends.atHigh _ (Total.ey₂_all h s p) q1)
  pour_all hs p m := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         exact Sends.atHigh _ (Total.pour_all h hs p m) (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@pour z ρ o F qi1 p _ m)))
  lo_all s t p := by (set_option backward.isDefEq.respectTransparency false in
                      exact Sends.atHigh _ (Total.lo_all h s t p) (@Rules.epi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (@lo z ρ o F s t p)))
  cost_all s p m := by
    have H := h.cost_all s p m
    rw [sq, abs_le] at H ⊢
    constructor
    · rw [← zero_sub]
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := Tune.Span.sub (@Tune.zero _ _ _) (@unit_mul z ρ o F _ _ (@Tune.Fix.mul _ _ _ _ _ _ _ (@fix_B z ρ o F) (@fix_B z ρ o F)))
       exact Sends.atHigh _ (@Eq.trans_le _ _ _ _ _ (@zero_sub _ _ _) (@And.left _ _ H)) (Rules.span_le q1 (@cost z ρ o F s p m)))
    · (set_option backward.isDefEq.respectTransparency false in
       have q1 := Rules.span_le (@cost z ρ o F s p m) (@unit_mul z ρ o F _ _ (@Tune.Fix.mul _ _ _ _ _ _ _ (@fix_B z ρ o F) (@fix_B z ρ o F)))
       exact Sends.atHigh _ (@And.right _ _ H) q1)

theorem good {g : GridAction z.toSheets} {g' : GridAction o.out.toSheets}
    {U u} (h : GoodCut z g U)
    (m : ∀ x, (F.V x).Matches (z.restrict U x) (o.out.restrict u x))
    (ht : o.out.height u = 0)
    (k : ∀ A, u.image (o.out.track A) ≤ u)
    (l : ∀ M, u.image (g'.strut M) ≤ u) :
    GoodCut o.out g' u where
  den_le := bot_le
  ht := ht
  track := k
  strut := l
  dim_restrict hx := by
    have H := h.dim_restrict hx
    rw [mul_comm] at H ⊢
    (suffices q0 : (by rename_i qi1; exact (Scale.Mod ρ.L qi1) : Prop) from (by
        rename_i qi1
        set_option backward.isDefEq.respectTransparency false in
        have q1 := Tune.Fix.times (@Tune.fix_res _ _ _ qi1 q0) (Portal.Matches.dim (m 1))
        exact Sends.atHigh _ H (Rules.span_eq (Portal.Matches.dim (m qi1)) q1)))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q6 := Iff.refl (¬Grow 2 (Scale.v (KitParts.out o).G) 1)
     have q7 := And.left (Settings.on_G ((KitParts.out o).toSettings))
     have q8 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v ρ.L) q4) q6 q7
     let q9 := z.toSettings
     have q10 := And.right (Settings.on_sharp ((KitParts.out o).toSettings))
     have q11 := Tropic.Step.cmp_link q3 (Scale.v q9.sharp) (Scale.v ρ.L) q4 q10 (Tropic.Step.cmp_z _ _ _ _ q8)
     have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (KitParts.out o).u) (KitParts.out o).bar q4) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q9))
     have q13 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (Params.d (KitParts.out o).toParams)) (Scale.v q9.r)) (Scale.v q9.h)) (Scale.v ρ.L))
     have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
     have q15 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => qi1)) }) 1 ((KitParts.out o).bar) 7 rfl rfl
     have q16 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => qi1)) }) 0 q4 7 rfl rfl
     have q17 := And.right (Settings.on_r ((KitParts.out o).toSettings))
     have q18 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q16 q17 (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q14)
     have q19 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (Params.d (KitParts.out o).toParams)) (KitParts.out o).bar q4) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
     have q20 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => qi1)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q15 q19 q11 _ q18 q20
     have q22 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q9.r) (Scale.v q9.h) q4) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q23 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => qi1)) }) 2 (Scale.v q9.h) 7 rfl rfl
     have q24 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => (KitParts.out o).bar) fun h => Scale.v q9.h)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
       Tropic.Step.cost q3 (Scale.v q9.h)) fun h => Scale.v ρ.L) (Tropic.fork q3 5 (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) fun h => qi1)) }) 3 (Tropic.Step.cost q3 (Scale.v q9.h)) 7 rfl rfl
     have q25 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (Params.d (KitParts.out o).toParams)) (Scale.v q9.r)) (Scale.v q9.h)) (Scale.v ρ.L))
     have q26 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q23 _ _ q24 (Tropic.Step.cost_lb q3 (Scale.v q9.h)) (Tropic.Step.cmp_z _ _ _ _ q22) q25
     have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ q26
     have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q16)) _ q27
     have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q11 _ q28 (@Tropic.checked q3 _ _ 7 rfl rfl)
     have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q16)) _ (@Tropic.Mag.plus q3 _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 7 rfl rfl)
       (@Tropic.Mag.rightMark q3 _ _ _ q13)) _ (@Tropic.Mag.weak q3 _ _ _ _ _ (@Tropic.spot_intro q3 _ 4 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 7 rfl rfl) (@Tropic.Step.cost_lb q3 _) (Tropic.Step.cmp_z _ _ _ _ q8) q25))
     have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q3 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G ((KitParts.out o).toSettings))))) q11 _ q30
       (@Tropic.checked q3 _ _ 7 rfl rfl)
     have q32 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q29) q31
     have q34 := fun (q1 : ¬Scale.Mod ρ.L qi1) => have q33 := (Tropic.Mag.joinOut _ _ _ _ q32 (@Tropic.Mag.forceOut q3 _ _ _ q4 _ q16 qi1 _ (@Tropic.spot_intro q3 _ 6 qi1 7 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q3 _ _ _ qi1 _
       (@Tropic.spot_intro q3 _ 6 qi1 7 rfl rfl) q4 _ q16 (@And.right _ _ hx) (@Tropic.Step.cmp_z q3 _ qi1 q4 q1) (@Tropic.Mag.leftMark q3 _ _ _ q14)) (@Tropic.checked q3 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q33 :)
     exact Classical.byContradiction q34)
  ev hs hx := by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2
                  have q1 := Rules.sub_le (Portal.Maps.image (@ev z ρ o F qi1 qi2) (m qi2)) (m (Slot.mu qi1))
                  exact Sends.atHigh _ (GoodCut.ev h hs hx) q1)
  br hs hk := by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2
                  have q1 := Portal.Maps.image (@br z ρ o F qi1 qi2) (m (Slot.mu qi1))
                  exact Sends.atHigh _ (GoodCut.br h hs hk) (Rules.sub_le q1 (m (Slot.mu qi1))))
  ey_image_dim hs hp hx := by
    have H := h.ey_image_dim hs hp hx
    rw [mul_comm (Sheets.mass _ _)] at H ⊢
    (suffices q0 : (by rename_i qi1 qi2 qi3; exact (Scale.Mod ρ.L (Slot.mu qi1)) : Prop) from (by
        rename_i qi1 qi2 qi3
        set_option backward.isDefEq.respectTransparency false in
        have q1 := Portal.Maps.image (@ey z ρ o F qi1 qi2 qi3) (middle _ _ qi2 (m qi3))
        have q2 := Tune.Fix.times (@Tune.fix_res _ _ _ _ q0) (Portal.Matches.dim (m 1))
        have q3 := Rules.span_eq (Portal.Matches.dim q1) (Tune.Fix.times (@fix_B z ρ o F) q2)
        exact Sends.atHigh _ H q3))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.two q3
     let q5 := Tropic.Step.one q3
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 := (KitParts.out o).toParams
     have q8 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v ρ.L) q5) (Iff.refl (¬Grow 2 (Scale.v q7.G) 1)) (And.left (Settings.on_G q7.toSettings))
     let q9 := z.toSettings
     have q10 := Tropic.Step.cmp_link q3 (Scale.v q9.sharp) (Scale.v ρ.L) q5 (And.right (Settings.on_sharp q7.toSettings)) (Tropic.Step.cmp_z _ _ _ _ q8)
     let q12 := Tropic.Step.zero q3
     have q14 := fun (q11 : Tropic.Good q3 false false (Slot.t qi1)) => @Iff.mp (0 < Slot.t qi1) (¬Tropic.Good q3 true true (Slot.t qi1)) (Tropic.Op.ltNot q3 q12 (Slot.t qi1)) (Slot.t_pos qi1) (Tropic.Step.of_zero q3 (Slot.t qi1) true q11)
     let q16 := HB.ell (Slot.I qi1)
     have q18 := fun (q15 : Tropic.Good q3 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q3 true true q16) (Tropic.Op.ltNot q3 q12 q16) (HB.ell_pos (Slot.I qi1)) (Tropic.Step.of_zero q3 q16 true q15)
     have q19 := Tropic.Step.prod_nz q3 (Slot.t qi1) q16 (Slot.t qi1 * Slot.ell qi1) rfl q14 q18
     let q20 := Params.slotCap q7
     let q21 := Params.floorWide q7
     let q22 := Scale.v (Params.d q7)
     let q23 := Scale.v q9.h
     let q24 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 7 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => Slot.t qi1 * Slot.ell qi1) (Tropic.fork q3 2 (fun h => Slot.t qi1) fun h => q16))
                                        (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => Tropic.Step.cost q3 q20) fun h => q20) (Tropic.fork q3 6 (fun h => q21) fun h => Tropic.Step.cost q3 q21))) (Tropic.fork q3 11 (Tropic.fork q3 9
       (Tropic.fork q3 8 (fun h => q22) fun h => Tropic.Step.cost q3 q22) (Tropic.fork q3 10 (fun h => q7.bar) fun h => q23)) (Tropic.fork q3 13 (Tropic.fork q3 12 (fun h => Tropic.Step.cost q3 q23) fun h => Scale.v ρ.L) (Tropic.fork q3 14
       (fun h => Tropic.Step.cost q3 (Scale.v ρ.L)) (Tropic.fork q3 15 (fun h => Tropic.Op.sub q3 (Slot.t qi1) q20) fun h => Tropic.Op.sub q3 q5 q16)))) }
     have q25 := Tropic.spot_intro q3 q24 2 (Slot.t qi1) 13 rfl rfl
     have q26 := Tropic.spot_intro q3 q24 1 (Slot.t qi1 * Slot.ell qi1) 13 rfl rfl
     have q27 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t qi1 * Slot.ell qi1)
     have q28 := Tropic.Mag.ofMul _ _ _ _ q25 _ _ (Tropic.spot_intro q3 q24 3 q16 13 rfl rfl) _ _ q26 q27 q19
     have q29 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v ρ.L) q20) q21) q22) (Scale.v q9.r)) q23) _ q28
     have q30 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v ρ.L) q20) q21) q22) (Scale.v q9.r)) q23)
     have q31 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
     have q32 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q31)
     have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q3 q24 4 _ 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q32)
     let q34 := Scale.v q7.u
     have q35 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q20 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q7)))
     have q36 := Tropic.spot_intro q3 q24 4 (Tropic.Step.cost q3 q20) 13 rfl rfl
     have q37 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v ρ.L) q20) q21) q22) (Scale.v q9.r)) q23)
     have q38 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q24 5 q20 13 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q3 q20) (Tropic.Step.cmp_z _ _ _ _ q35) q37
     have q41 := Tropic.spot_intro q3 q24 15 (Tropic.Op.sub q3 (Slot.t qi1) q20) 13 rfl rfl
     have q42 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.t qi1) q20)) (Tropic.Op.leSub q3 (Slot.t qi1) q20) (@And.right _ _ (@And.right _ _ hs))
     have q43 := Tropic.Lin.ofGood _ _ _ (Slot.t qi1) _ _ _ q41 q42
     have q47 := fun (q39 : ¬Tropic.Promo q3 true (Slot.t qi1) q20) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q24 5 q20 13 rfl rfl) q39 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 5))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q24 _ _ _ (@Tropic.Lin.radd q3 q24 _ _
       (@Tropic.spot_intro q3 q24 15 _ 13 rfl rfl) q20 _ (Tropic.spot_intro q3 q24 5 q20 13 rfl rfl) _ _ q25 (@Tropic.Op.subRow q3 _ q20))) _ q44 :);
       (Tropic.Lin.finish q3 q24 true (Slot.t qi1) true (Tropic.Pack.spot (Nat.pow 13 2)) q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q45 0 (@Tropic.checked q3 q24 _ 13 rfl rfl) (@Iff.mp _ _
       (Tropic.Op.ltNot q3 q12 (Slot.t qi1)) (Slot.t_pos qi1)) :)
     have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
     have q49 := Tropic.Mag.weak _ _ _ q4 _ _ q25 _ _ (Tropic.spot_intro q3 q24 5 q20 13 rfl rfl) q48 q14 q37
     have q51 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q3 q24 _ (@Tropic.Lin.radd q3 q24 _ _ (@Tropic.spot_intro q3 q24 16 _ 13 rfl rfl) q16 _ (Tropic.spot_intro q3 q24 3 q16 13 rfl rfl) q5 _
       (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) (@Tropic.Op.subRow q3 q5 q16)))
     have q55 := fun (q53 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q5 q16)) => @Iff.mp (q16 < 1) _ (Tropic.Op.ltNot q3 q16 q5) (Slot.ell_lt qi1) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q5 q16) (@Tropic.Step.sign_cover q3 _ q53))
     have q56 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q3 q24 16 _ 13 rfl rfl) (Classical.byContradiction q55)
     have q59 := fun (q50 : ¬Tropic.Cmp q3 q4 q16 q5) => have q52 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) q50 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 0))) q52 (Tropic.Pack.spot (Nat.pow 13 16)) q56 :); (Tropic.Lin.finish q3 q24 true q16 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q3 q24 3 q16 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q57) 0
                                                                          (@Tropic.checked q3 q24 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q3 q12 q16) (HB.ell_pos (Slot.I qi1))) :)
     have q60 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q24 3 q16 13 rfl rfl) _ _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) (Classical.byContradiction q59) q18 q37
     have q61 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q49 _ q60)
     have q62 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q33) _ q61
     have q63 := Tropic.checked q3 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
     have q65 := @Iff.mp _ (¬Tropic.Cmp q3 q20 q21 q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q7)))
     have q66 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q21 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q7)))
     have q67 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q24 6 q21 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q24 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q3 q21) (Tropic.Step.cmp_z _ _ _ _ q66) q37
     have q68 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q24 _ q21 _ (@Tropic.spot_intro q3 q24 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q21 (Tropic.Mag.leftMark _ _ _ _ q31))) _ q67
     have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q24 _ _ (@Tropic.Mag.ofOne q3 q24 _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl))) _ q68
     have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q24 6 q21 13 rfl rfl) q65 q10 _ q69 (@Tropic.checked q3 q24 _ 13 rfl rfl)
     have q71 := @Iff.mp _ (¬Tropic.Cmp q3 q21 q22 q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q7)))
     have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q24 _ _ (@Tropic.Mag.ofOne q3 q24 _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl))) _ (@Tropic.Mag.plus q3 q24 _ _ (@Tropic.Mag.marked q3 q24 _ q22 _
       (@Tropic.spot_intro q3 q24 9 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q22 q31)) _ (@Tropic.Mag.weak q3 q24 _ q4 q22 _ (Tropic.spot_intro q3 q24 8 q22 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q24 9 _ 13 rfl rfl)
       (@Tropic.Step.cost_lb q3 q22) (@Tropic.Step.cmp_z q3 q21 q22 q5 q71) q37))
     have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q24 8 q22 13 rfl rfl) q71 q10 _ q72 (@Tropic.checked q3 q24 _ 13 rfl rfl)
     have q75 := @Iff.mp _ (¬Tropic.Cmp q3 q34 q7.bar q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q9))
     have q76 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 q24 10 _ 13 rfl rfl) _ _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q75) (@Tropic.Mag.rightMark q3 _ _ _
       (Tropic.Mag.leftMark _ _ _ _ q30))
     have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q24 10 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q7))) q10 _ q76
       (@Tropic.checked q3 q24 _ 13 rfl rfl)
     have q78 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v q9.r) q23 q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
     have q79 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q24 11 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q3 q24 12 _ 13 rfl rfl) (Tropic.Step.cost_lb q3 q23) (Tropic.Step.cmp_z _ _ _ _ q78) q37
     have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q24 _ q23 _ (@Tropic.spot_intro q3 q24 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ q23 q30)) _ q79
     have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q24 _ _ (@Tropic.Mag.ofOne q3 q24 _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl))) _ q80
     have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q24 11 q23 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q10 _ q81
       (@Tropic.checked q3 q24 _ 13 rfl rfl)
     have q84 := Tropic.spot_intro q3 q24 13 (Scale.v ρ.L) 13 rfl rfl
     have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q24 _ _ (@Tropic.Mag.ofOne q3 q24 _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl))) _ (@Tropic.Mag.plus q3 q24 _ _ (@Tropic.Mag.marked q3 q24 _ _ _
       (@Tropic.spot_intro q3 q24 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ q20 q32)) _ (@Tropic.Mag.weak q3 q24 _ q4 _ _ q84 _ _ (@Tropic.spot_intro q3 q24 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q3 _)
       (Tropic.Step.cmp_z _ _ _ _ q8) q37))
     have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) _ _ q84 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (Settings.on_G q7.toSettings)))) q10 _ q85 (@Tropic.checked q3 q24 _ 13 rfl rfl)
     have q88 := fun (q1 : ¬Scale.Mod ρ.L (Slot.mu qi1)) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q24 0 q5 13 rfl rfl) _ _ q26 q1 q10 _ q62 q63 :); have q74 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q64 q70) q73 :); have q83 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q77) q82 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q86) :)
     exact Classical.byContradiction q88)
