-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Print

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable (g : GridAction z.toSheets) (h : b.Grid g)

def grid (g : GridAction z.toSheets) (h : b.Grid g) : GridAction b.sheets where
  strut := g.strut
  legal_strut := g.legal_strut
  strut_one := g.strut_one
  strut_add := g.strut_add
  strut_mul := g.strut_mul
  strut_track := g.strut_track
  den_img M := (h M).1
  image_strut {M x y u} cheap hx hy cov := by
    rw [(b.ax (b.slim hx)).hi,(b.ax (b.slim hy)).hi,z.zone_restrict,z.zone_restrict]
    intro _ _ t
    obtain ⟨_,s,rfl⟩ := Zone.mem_image.mp t
    obtain ⟨_,i,_,d,rfl⟩ := Zone.mem_sup.mp s
    obtain ⟨j,k⟩ := Zone.mem_inf.mp i
    rw [act_add]
    exact Zone.mem_sup.mpr ⟨_,Zone.mem_inf.mpr
      ⟨(h M).2 (Zone.act_mem_image _ j),
        g.image_strut cheap (b.width hx) (b.width hy) (b.near_le cov) (Zone.act_mem_image _ k)⟩,
      _,(h M).1 (Zone.act_mem_image _ d),rfl⟩

theorem bounded {W} (l : RadixSync g W b.L) (u : RadixSync g W b.U) :
    Bounded b.paper (b.grid g h) W b.U where
  v_le _ := sup_le inf_le_left b.le
  zero := u.ht
  den_track := l.track
  top_track := u.track
  top_strut := u.strut
  dimension := by
    change _ - b.L.dim = b.amount * z.G.res W
    rw [u.dim,l.dim,amount, ← mul_sub,mul_comm]

section
variable {T} (s : Sync z T) (l : b.L ≤ T) (u : T ≤ b.U)
include l u

theorem zone_stripe {x} (hx : b.paper.Width x) :
    (b.paper.restrict T x).zone = (z.restrict T x).zone ⊔ b.L := by
  rw [b.paper.zone_restrict_of l]
  change T ⊓ b.sheets.v x = _
  rw [(b.ax (b.slim hx)).hi,z.zone_restrict,z.zone_restrict]
  change T ⊓ (b.U ⊓ z.v x ⊔ b.L) = _
  rw [← inf_sup_assoc_of_le _ l,← inf_assoc,inf_eq_left.mpr u]

theorem stripe {x} (hx : b.paper.Width x) :
    b.paper.restrict T x = (b.rx x).down (z.restrict T x) := by
  apply Sub.zone_injective
  rw [b.zone_stripe l u hx]
  exact ((b.ax (b.slim hx)).down_zone _).trans (by
    rw [inf_eq_right.mpr (Sub.zone_le.mpr (z.restrict_mono u x))]; rfl) |>.symm

theorem stripe_dim {x} (hx : b.paper.Width x) :
    (b.paper.restrict T x).dim = (z.restrict T x).dim - (z.restrict b.L x).dim := by
  rw [b.stripe l u hx]
  exact ((b.fx (b.slim hx)).dim_down _).trans (by
    rw [inf_eq_left.mpr (z.restrict_mono u x),inf_eq_right.mpr (z.restrict_mono l x)])

theorem stripe_mass : b.paper.mass T = z.mass T - z.mass b.L :=
  b.stripe_dim l u (by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        let q2 := (paper b).toParams
                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                        let q5 := Tropic.Step.one q4
                        have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                        let q8 := Params.d q2
                        have q11 := fun (q9 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q9)
                        let q14 := q2.toSettings
                        have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q14.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                        have q16 := Tropic.Step.cmp_link q4 (Scale.v q14.sharp) (Scale.v q14.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
                        have q17 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v q8)
                        have q18 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                        have q20 := fun (q1 : ¬Params.Width q2 1) => have q13 := (fun (q7 : Tropic.Cmp q4 (Scale.v q8) q5 q5) => have q12 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod q8 1)
                          (Classical.byContradiction q11) q7 :); (q1 q12 :) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q13 q16 _ q17 q18 :); (Tropic.Mag.finish _ _ q19 :)
                        exact Classical.byContradiction q20))

include s

theorem stripe₂ {x p} (hx : b.paper.Width x) (hp : z.Has p) :
    b.paper.onDouble p (b.paper.restrict T x) = (b.rf₂ x p).down (z.bind₂ T p x) := by
  have fl : z.height (z.restrict T x).zone = 0 := by
    rw [z.zone_restrict]
    exact z.Q.ht_zero_inf s.ht (z.ht_v x)
  apply Sub.zone_injective
  rw [b.paper.zone_onDouble,b.zone_stripe l u hx]
  exact (z.Q.red_sup fl b.syncL.ht hp).trans <| Eq.symm <|
    ((b.af₂ (b.slim hx) hp).down_zone _).trans (by
      rw [inf_eq_right.mpr (Sub.zone_le.mpr (z.bind₂_mono u p x)),
        Plates.bind₂,z.zone_onDouble]; rfl)

theorem stripe_vy {x p} (hx : b.paper.Width x) (hp : z.Has p) :
    b.paper.onMiddle p (b.paper.restrict T x) = (b.rf x p).down (z.bind T p x) := by
  rw [Plates.onMiddle,b.stripe₂ s l u hx hp]
  exact (b.slice (b.slim hx) hp).2.drip_down (b.ff₂ (b.slim hx) hp)
    (z.bind₂_mono l p x) (z.bind₂_mono u p x)

end

theorem cuts {W T} (s : RadixSync g W T) (l : b.L ≤ T) (u : T ≤ b.U) :
    GoodCut b.paper (b.grid g h) T where
  den_le := l
  ht := s.ht
  track := s.track
  strut := s.strut
  dim_restrict hx := by
    rw [b.stripe_dim l u hx,b.stripe_mass l u,s.dim_restrict (b.width hx),
      b.syncL.dim_restrict (b.width hx),← sub_mul]
    rfl
  ev hs hx := by
    rw [b.stripe l u hx,b.stripe l u hs.mu]
    exact ((b.sends_ev hs hx).down_le _).trans (down_mono _ (s.ev hs (b.width hx)))
  br hs a := by
    rw [b.stripe l u hs.mu]
    exact ((b.sends_br hs a).down_le _).trans (down_mono _ (s.br hs (b.cheapB a)))
  ey_image_dim {t p x} hs hp hx := by
    have live : z.Live t := hs
    have good : z.Has p := hp
    have wide := b.wide hx
    rw [b.stripe_mass l u,b.stripe_vy s.toSync l u hx.width hp,
      (b.sends_ey hs hp hx.width).image_down (b.ff (b.slim hx.width) hp) (z.bind_mono u p x),
      s.ey_eq live good wide.width (by (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        let q2 := Scale.v z.sharp
                                        let q3 := Slot.t t * HPrime.log p
                                        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                        let q7 := Tropic.Step.two q6
                                        let q8 := (paper b).toParams
                                        let q9 := Params.floorWide q8
                                        let q10 := Tropic.Step.one q6
                                        let q11 := Tropic.Op.sub q6 q9 q10
                                        let q12 := q3 - x
                                        let q13 := max q12 0
                                        let q14 := Tropic.Step.zero q6
                                        let q15 := Tropic.Op.sub q6 q13 q14
                                        let q16 := Tropic.Op.sub q6 q9 x
                                        have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q18 := Tropic.Op.inv q6 2
                                        let q19 := Params.slotCap q8
                                        let q20 := Tropic.Op.sub q6 (Slot.t t) q19
                                        let q21 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                        let q22 := Tropic.Op.sub q6 q21 (HPrime.log p)
                                        let q23 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q14) (Tropic.fork q6 2 (fun h => q13) fun h => q12))
                                                                           (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => x) fun h => q3) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q13 q12) (Tropic.fork q6 7 (fun h => q16) fun h => q9))))
                                                                           (Tropic.fork q6 13 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q18) fun h => q10) (Tropic.fork q6 11 (fun h => q11) (Tropic.fork q6 12 (fun h => q20) fun h =>
                                          q19))) (Tropic.fork q6 15 (Tropic.fork q6 14 (fun h => Slot.t t) fun h => HPrime.log p) (Tropic.fork q6 16 (fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 17 (fun h => q21) fun h => q22)))) }
                                        have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q23 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 4 x 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 5 q3 23 rfl rfl) (Tropic.Op.subRow q6 q3 x)
                                        have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q23 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 2 q13 23 rfl rfl)
                                          (Tropic.Op.subRow q6 q13 q12)
                                        have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q25
                                        have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q23 7 q16 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 4 x 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 8 q9 23 rfl rfl) (Tropic.Op.subRow q6 q9 x)
                                        have q28 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                        have q29 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q23 9 q18 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 10 q10 23 rfl rfl) _ _ q28
                                        have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.radd q6 q23 q11 _ (@Tropic.spot_intro q6 q23 11 q11 23 rfl rfl) q10 _
                                          (Tropic.spot_intro q6 q23 10 q10 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q23 8 q9 23 rfl rfl) (@Tropic.Op.subRow q6 q9 q10)))
                                        have q31 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q30)
                                        have q33 := @Iff.mp _ (¬Tropic.Cmp q6 q19 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q8)))
                                        let q34 := q8.toSettings
                                        let q35 := Scale.v q34.G
                                        have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q35 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                        have q37 := Tropic.Step.cmp_link q6 (Scale.v q34.sharp) q35 q10 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q36)
                                        have q38 := Tropic.spot_intro q6 q23 14 (Slot.t t) 23 rfl rfl
                                        have q39 := Tropic.spot_intro q6 q23 15 (HPrime.log p) 23 rfl rfl
                                        have q42 := fun (q40 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q14 (Slot.t t)) (Slot.t_pos t)
                                          (Tropic.Step.of_zero q6 (Slot.t t) true q40)
                                        have q44 := Tropic.Op.scaleMul _ _ _ q21 _ _ (Tropic.Op.divRow q6 q10 2) (Tropic.Op.oneRow q6)
                                        have q45 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q23 17 q21 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 9 q18 23 rfl rfl) _ _ q44
                                        have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q23 18 q22 23 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro q6 q23 17 q21 23 rfl rfl) (Tropic.Op.subRow q6 q21 (HPrime.log p))
                                        have q47 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46)
                                        have q48 := @Iff.mp _ (Tropic.Good q6 true true q22) (Tropic.Op.leSub q6 q21 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                        have q49 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q23 18 q22 23 rfl rfl) q48
                                        have q52 := fun (q43 : ¬Tropic.Promo q6 true q18 (HPrime.log p)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))
                                          (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q43) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q49 :);
                                          (Tropic.Lin.finish q6 q23 true q18 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q6 q23 9 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 23 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18))
                                             (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q50) 0 (@Tropic.checked q6 q23 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q28) :)
                                        have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                        have q56 := fun (q54 : Tropic.Good q6 false false q18) => Tropic.Op.scalePos _ _ _ _ q28 (Tropic.Step.of_zero _ _ true q54)
                                        have q57 := Tropic.Step.prod_nz q6 (Slot.t t) (HPrime.log p) q3 rfl q42 (Tropic.Step.cmp_link _ q7 _ _ q53 q56)
                                        have q58 := Tropic.Mag.ofMul _ _ _ _ q38 _ _ q39 _ _ (Tropic.spot_intro q6 q23 5 q3 23 rfl rfl) rfl q57
                                        let q59 := Scale.v q34.u
                                        let q60 := Tropic.Mag.join q6 q19 q59
                                        have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q60)
                                        have q62 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q23 16 _ 23 rfl rfl) q61
                                        have q63 := @Iff.mp _ (¬Tropic.Cmp q6 q59 q19 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q8)))
                                        have q64 := Tropic.spot_intro q6 q23 16 (Tropic.Step.cost q6 q19) 23 rfl rfl
                                        have q65 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q23 13 q19 23 rfl rfl) _ _ q64 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q6 q60)
                                        have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q60 _ q58) _ (Tropic.Mag.plus _ _ _ _ q62 _ q65)
                                        have q67 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q60)
                                        have q68 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q6 q23 10 q10 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q34 p) hp) (Tropic.Step.cmp_link _ q7 _ _ q53 q56) q67
                                        have q71 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q23 9 q18 23 rfl rfl) _ _ q39 q53 q56 (Tropic.Mag.twoMark q6 q60)
                                        have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q59 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q8)))
                                        have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q23 10 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 13 q19 23 rfl rfl) q63 q37 _ (@Tropic.Mag.plus q6 q23 q60 _
                                          (@Tropic.Mag.ofUnit q6 q23 q60 _ (@Tropic.Mag.ofOne q6 q23 _ (Tropic.spot_intro q6 q23 10 q10 23 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q62 _ q65)) (@Tropic.checked q6 q23 _ 23 rfl rfl)
                                        have q78 := fun (q70 : Tropic.Cmp q6 q7 q9 q18) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 9 q18 23 rfl rfl) q70
                                          (Tropic.Step.cmp_z _ _ _ _ q72) (Tropic.Mag.twoMark q6 q60) :); have q74 := (Tropic.Mag.plus _ _ _ _ q68 _ (Tropic.Mag.plus _ _ _ _ q71 _ q73) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (Tropic.spot_intro q6 q23 10 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 8 q9 23 rfl rfl) q33 q37 _ q74 (@Tropic.checked q6 q23 _ 23 rfl rfl) :);
                                          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q76) :)
                                        have q79 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q23 9 q18 23 rfl rfl) q78
                                        have q80 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q79 2
                                        have q85 := fun (q69 : ¬Tropic.Cmp q6 q7 q9 q11) => have q81 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q23 11 q11 23 rfl rfl) q69 :);
                                          have q82 := (Tropic.Lin.plus _ _ _ _ _ q80 (Tropic.Pack.spot (Nat.pow 23 11)) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q23 _ q9 _ q30) _ q82 :);
                                          (Tropic.Lin.finish q6 q23 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q23 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 23 9)) 2) (Tropic.Pack.spot (Nat.pow 23 11)))) q83 0 (@Tropic.checked q6 q23 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q72) :)
                                        have q86 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 11 q11 23 rfl rfl) (Classical.byContradiction q85) (Tropic.Step.cmp_z _ _ _ _ q72)
                                          (Tropic.Mag.twoMark q6 q60)
                                        have q90 := fun (q87 : Tropic.Good q6 false false q11) => have q88 := (@Iff.mpr _ (Tropic.Good q6 true true q11) (Tropic.Op.leSub q6 q9 q10) (Tropic.Step.of_zero _ _ true q87) :);
                                          (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q6 q10 q9) (And.left (Params.gaps_floorWide q8)) q88 :)
                                        have q94 := @Iff.mp _ (Tropic.Good q6 true true q20) (Tropic.Op.leSub q6 (Slot.t t) q19) (@And.right _ _ (@And.right _ _ hs))
                                        have q95 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q6 q23 12 q20 23 rfl rfl) q94
                                        have q99 := fun (q92 : ¬Tropic.Promo q6 true (Slot.t t) q19) => have q93 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q23 13 q19 23 rfl rfl) q92 :); have q96 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q23 _ _ _
                                          (@Tropic.Lin.radd q6 q23 q20 _ (@Tropic.spot_intro q6 q23 12 q20 23 rfl rfl) q19 _ (Tropic.spot_intro q6 q23 13 q19 23 rfl rfl) _ _ q38 (@Tropic.Op.subRow q6 _ q19))) _ q96 :);
                                          (Tropic.Lin.finish q6 q23 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 23 14)) q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                                             (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 23 12))))) q97 0 (@Tropic.checked q6 q23 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q14 (Slot.t t)) (Slot.t_pos t)) :)
                                        have q100 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q99)
                                        have q101 := Tropic.Mag.weak _ _ _ q7 _ _ q38 _ _ (Tropic.spot_intro q6 q23 13 q19 23 rfl rfl) q100 q42 (Tropic.Mag.twoMark q6 q60)
                                        have q105 := fun (q32 : Tropic.Cmp q6 q7 q11 q3) => have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q23 11 q11 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 5 q3 23 rfl rfl) q32 q90
                                          (Tropic.Mag.twoMark q6 q60) :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q86) _ (Tropic.Mag.plus _ _ _ _ q91 _ q101) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                          (Tropic.spot_intro q6 q23 10 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 8 q9 23 rfl rfl) q33 q37 _ (Tropic.Mag.plus _ _ _ _ q66 _ q102) (@Tropic.checked q6 q23 _ 23 rfl rfl) :);
                                          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q76) :)
                                        have q106 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q23 5 q3 23 rfl rfl) q105
                                        have q109 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q6 q23 _ (@Tropic.Lin.radd q6 q23 q15 _ (@Tropic.spot_intro q6 q23 0 q15 23 rfl rfl) q14 _
                                          (@Tropic.spot_intro q6 q23 1 q14 23 rfl rfl) q13 _ (Tropic.spot_intro q6 q23 2 q13 23 rfl rfl) (@Tropic.Op.subRow q6 q13 q14)))
                                        have q110 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                        have q111 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q23 1 q14 23 rfl rfl) q110
                                        have q112 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q6 q23 0 q15 23 rfl rfl) (Tropic.Op.maxY q6 q12 q14)
                                        have q113 := Tropic.Lin.plus q6 q23 true q13 (Tropic.Pack.spot (Nat.pow 23 1)) q111 (Tropic.Pack.spot (Nat.pow 23 0)) q112
                                        have q115 := fun (q108 : ¬Tropic.Good q6 true false q13) => Tropic.Lin.finish q6 q23 true q13 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q23 2 q13 23 rfl rfl) (Tropic.Pack.plus
                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q109 _ q113) 0 (@Tropic.checked q6 q23 _ 23 rfl rfl) q108
                                        have q117 := fun (q107 : Tropic.Promo q6 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q107 (Classical.byContradiction q115)
                                        have q118 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q23 2 q13 23 rfl rfl) q117
                                        have q119 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q106 (Tropic.Pack.spot (Nat.pow 23 2)) q118
                                        have q120 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q31) _ q119
                                        have q121 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q9 x) (@And.right _ _ hx)
                                        have q122 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q23 7 q16 23 rfl rfl) q121
                                        have q125 := fun (q123 : ¬Tropic.Good q6 true false q18) => Tropic.Op.scalePos _ _ _ _ q28 (Tropic.Step.sign_cover _ _ q123)
                                        have q126 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q23 9 q18 23 rfl rfl) (Classical.byContradiction q125)
                                        have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q126 2
                                        have q128 := Tropic.Lin.plus q6 q23 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q122 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2) q127
                                        have q133 := fun (q131 : Tropic.Good q6 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q6 q10 q9) (And.left (Params.gaps_floorWide q8)) (@Iff.mpr _ _ (Tropic.Op.leSub q6 q9 q10) q131)
                                        have q135 := fun (q4 : ¬Tropic.Cmp q6 q7 q11 (Tropic.Op.sub q6 q13 q12)) => have q129 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q23 6 _ 23 rfl rfl) q4 :);
                                          have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q129 _ q128 :);
                                          (Tropic.Lin.finish q6 q23 true q11 true (Tropic.Pack.spot (Nat.pow 23 11)) (@Tropic.spot_intro q6 _ 11 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 23 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
                                             (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q120 _ q130) 0 (@Tropic.checked q6 q23 _ 23 rfl rfl) q133 :)
                                        have q136 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q135) q90
                                        have q137 := Tropic.Step.of_zero _ q15 true (Tropic.Op.maxComp q6 q12 q14 q136)
                                        have q138 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q23 0 q15 23 rfl rfl) q137
                                        have q139 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                        have q140 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q6 q23 1 q14 23 rfl rfl) q139
                                        have q141 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q138
                                        have q142 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q23 0 q15 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 1 q14 23 rfl rfl) _ _ (Tropic.spot_intro q6 q23 2 q13 23 rfl rfl)
                                          (Tropic.Op.subRow q6 q13 q14)
                                        have q143 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q142) _ q141
                                        have q151 := fun (q1 : ¬AlmostLE q2 q3 x) => have q146 := (fun (q145 : ¬Tropic.Cmp q6 q2 q10 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q145) :); have q149 := (fun (q144 : Tropic.Good q6 true true q13) =>
                                          have q147 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q115) q144 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q146) q37 q147 :) :);
                                          (Tropic.Lin.finish q6 q23 true q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 23 0))))) q143 0 (@Tropic.checked q6 q23 _ 23 rfl rfl) q149 :)
                                        exact Classical.byContradiction q151))]
    exact ((b.fy hs hp .canon).dim_down _).trans (by
      rw [inf_eq_left.mpr (z.knot_mono u ..),inf_eq_right.mpr (z.knot_mono l ..),
        (s.free_knot live good _).dim,(b.syncL.free_knot live good _).dim,← mul_sub,← sub_mul]; rfl)

end Span

end OAI.NumberTheory.RankCircuits.Square
