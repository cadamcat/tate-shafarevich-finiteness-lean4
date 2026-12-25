-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Rebase.Knot
public import OAI.NumberTheory.EllipticRank.Rebase.MM

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

section
variable {G : Scale} {kx : Sig G} {C : HX G kx} {X Y Z : C.Obj}
variable (f : Z ⟶ₕ Z) (x : X ⟶ₕ Z) (y : Y ⟶ₕ Z)

theorem codim_ker (x : X ⟶ₕ Z) (U : X.Sub) :
    U.zone.dim - (U ⊓ x.ker).zone.dim = (x.image U).dim := by
  have h := x.dim_inf_ker_add_image U
  unfold Obj.Sub.dim at *
  linarith

def toll : X ×ₕ Y ⟶ₕ Z := (-f.comp x).copair y

theorem toll_ker : (toll f x y).ker = (x.prod y).preimage f.graph := by
  ext; simp [toll]
  rw [add_comm,← sub_eq_add_neg,sub_eq_zero,eq_comm]

theorem toll_image (U : X.Sub) (V : Y.Sub) :
    (toll f x y).image (U.prod V) = f.image (x.image U) ⊔ y.image V := by
  rw [← Hom.image_comp]
  ext
  rw [Hom.mem_image,Obj.Sub.mem_sup]
  constructor
  · rintro ⟨a,m,rfl⟩
    obtain ⟨u,v⟩ := Obj.Sub.mem_prod.mp m
    exact ⟨_,(f.comp x).mem_image_of_mem (U.neg_mem u),_,y.mem_image_of_mem v,by simp [toll]⟩
  · rintro ⟨a,m,b,n,rfl⟩
    obtain ⟨u,um,rfl⟩ := Hom.mem_image.mp m
    obtain ⟨v,vm,rfl⟩ := Hom.mem_image.mp n
    exact ⟨Obj.El.pair (-u) v, by simp [um,vm], by simp [toll]⟩

end

namespace Plates

section
variable {plain : Bool} (z : Plates plain)

/-- Cold measurement of a branch relation `ev(v) - A ev(u)`. -/
def row (s x y A) := toll (z.br s A) (z.ev s x) (z.ev s y)

theorem row_ker (s x y A) : (z.row s x y A).ker.zone = z.MM s x y A := by
  rw [row,toll_ker]
  rfl

end

variable (z : Plates true) [Rooted z]

def air : Air z := (Rooted.has_air (z := z)).choose
theorem breeze : AirPage z.air := (Rooted.has_air (z := z)).choose_spec

/-- Double-bar analogue. -/
def row₂ (s p x y A) := toll (z.air.fly₂ s p (z.atPrime p A)) (z.ey₂ s p x) (z.ey₂ s p y)

end Plates

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs

theorem row {x y A} (hx : z.Width x) (hy : z.Wide y) (ha : z.CheapB A) :
    (z.row s x y A).image ((z.restrict U x).prod (z.restrict U y)) = z.restrict U s.mu := by
  rw [Plates.row,toll_image,u.ev_eq hs hy.width (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := z.toParams
                                                     let q3 := q2.toSettings
                                                     let q4 := Scale.v q3.sharp
                                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                     let q8 := Tropic.Step.two q7
                                                     let q9 := Params.floorWide q2
                                                     let q10 := Tropic.Step.one q7
                                                     let q11 := Tropic.Op.sub q7 q9 q10
                                                     let q12 := Slot.mu s - y
                                                     let q13 := max q12 0
                                                     let q14 := Slot.t s * Slot.ell s
                                                     let q15 := Tropic.Step.zero q7
                                                     let q16 := Tropic.Op.sub q7 q13 q15
                                                     let q17 := Tropic.Op.sub q7 q9 y
                                                     let q18 := HB.ell (Slot.I s)
                                                     let q19 := Tropic.Op.sub q7 q10 q18
                                                     let q20 := Params.slotCap q2
                                                     let q21 := Tropic.Op.sub q7 (Slot.t s) q20
                                                     let q22 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                     have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q24 := Tropic.Op.sub q7 (Scale.v ⊥) q22
                                                     let q25 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q15) (Tropic.fork q7 2 (fun h => q13)
                                                                                        (Tropic.fork q7 3 (fun h => q12) fun h => y))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q14) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q13 q12)
                                                                                        fun h => q17)) (Tropic.fork q7 8 (fun h => q9) (Tropic.fork q7 9 (fun h => q19) fun h => q18)))) (Tropic.fork q7 15 (Tropic.fork q7 12
                                                       (Tropic.fork q7 11 (fun h => q10) fun h => q11) (Tropic.fork q7 13 (fun h => q21) (Tropic.fork q7 14 (fun h => q20) fun h => Slot.t s))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h =>
                                                       Tropic.Step.cost q7 q20) (Tropic.fork q7 17 (fun h => q22) fun h => 2)) (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 (Scale.v ⊥) 2) (Tropic.fork q7 20 (fun h => Scale.v ⊥) fun h =>
                                                       q24)))) }
                                                     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 4 y 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl)
                                                       (Tropic.Op.subRow q7 q14 y)
                                                     have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q25 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl)
                                                       (Tropic.Op.subRow q7 q13 q12)
                                                     have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
                                                     have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 7 q17 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 4 y 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl)
                                                       (Tropic.Op.subRow q7 q9 y)
                                                     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q19 _ (@Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q18 _
                                                       (@Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18))) _ (@Tropic.Lin.rzNeg q7 q25 _
                                                       (@Tropic.Lin.radd q7 q25 q11 _ (@Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl)
                                                       (@Tropic.Op.subRow q7 q9 q10)))
                                                     have q31 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
                                                     have q34 := fun (q32 : ¬Tropic.Good q7 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q15 q18) (HB.ell_pos (Slot.I s))
                                                       (Tropic.Step.sign_cover _ _ q32)
                                                     have q35 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) (Classical.byContradiction q34)
                                                     have q37 := @Iff.mp _ (¬Tropic.Cmp q7 q20 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                     let q38 := Scale.v q3.u
                                                     let q39 := q3.bar
                                                     have q40 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q39 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                     have q41 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q39 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q40)
                                                     have q42 := Tropic.spot_intro q7 q25 15 (Slot.t s) 23 rfl rfl
                                                     have q45 := fun (q43 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s)
                                                       (Tropic.Step.of_zero q7 (Slot.t s) true q43)
                                                     have q48 := fun (q46 : Tropic.Good q7 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q7 true true q18) (Tropic.Op.ltNot q7 q15 q18) (HB.ell_pos (Slot.I s))
                                                       (Tropic.Step.of_zero q7 q18 true q46)
                                                     have q49 := Tropic.Step.prod_nz q7 (Slot.t s) q18 q14 rfl q45 q48
                                                     have q50 := Tropic.Mag.ofMul _ _ _ _ q42 _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) rfl q49
                                                     have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q25 16 _ 23 rfl rfl) (Tropic.Mag.rootMark q7 q20)
                                                     have q52 := Tropic.Mag.ofUnit _ _ q20 _ q50
                                                     have q53 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q20 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                     have q54 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q25 16 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q20)
                                                       (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q7 q20)
                                                     have q56 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q25 18 2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
                                                     have q57 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q19 _ (@Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q18 _
                                                       (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18))) 2
                                                     have q58 := Tropic.spot_intro q7 q25 20 (Scale.v ⊥) 23 rfl rfl
                                                     have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 21 q24 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 17 q22 23 rfl rfl) _ _ q58 (Tropic.Op.subRow q7 (Scale.v ⊥) q22)
                                                     have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 _ _ (@Tropic.spot_intro q7 q25 19 _ 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 18 2 23 rfl rfl) _ _
                                                       (@Tropic.spot_intro q7 q25 20 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ q59
                                                     have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57) _ q60
                                                     have q64 := fun (q62 : ¬Tropic.Good q7 true false q19) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q18)
                                                       (@Tropic.Step.sign_cover q7 q19 q62))
                                                     have q65 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) (Classical.byContradiction q64)
                                                     have q66 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q65 2
                                                     have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q61) _ q66
                                                     have q68 := Tropic.spot_intro q7 q25 19 (Tropic.Op.sub q7 (Scale.v ⊥) 2) 23 rfl rfl
                                                     have q69 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) Scale.v_bot)
                                                     have q71 := @Iff.mp _ (Tropic.Good q7 false false q24) (Tropic.Op.eqSub q7 (Scale.v ⊥) q22) rfl
                                                     have q72 := Tropic.Lin.ofGood q7 q25 true q18 true q24 (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.spot_intro q7 q25 21 q24 23 rfl rfl) (Tropic.Step.of_zero _ _ true q71)
                                                     have q76 := fun (q55 : ¬Tropic.Promo q7 true q18 q22) => have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q25 17 q22 23 rfl rfl) q55 :);
                                                       have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) q72 :);
                                                       have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q68 q69) _ q73 :);
                                                       (Tropic.Lin.finish q7 q25 true q18 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 2)))
                                                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 23 11))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 18)))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 23 20)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21)))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q74) 1
                                                          (@Tropic.checked q7 q25 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q15 q18) (HB.ell_pos (Slot.I s))) :)
                                                     have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
                                                     have q78 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q25 17 q22 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@And.left _ _
                                                       (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q8 _ _ q77 q48) (Tropic.Mag.twoMark q7 q20)
                                                     have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q52 _ q51) _ (Tropic.Mag.plus _ _ _ _ q54 _ q78)
                                                     have q80 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 17 q22 23 rfl rfl) q77 q48 (Tropic.Mag.twoMark q7 q20)
                                                     have q83 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                     have q87 := fun (q82 : Tropic.Cmp q7 q8 q9 q18) => have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q82
                                                       (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q7 q20) :); have q85 := (Tropic.Mag.plus _ _ _ _ q78 _ (Tropic.Mag.plus _ _ _ _ q80 _ q84) :);
                                                       have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) q37 q41 _ q85
                                                       (@Tropic.checked q7 q25 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :)
                                                     have q88 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q87
                                                     have q89 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q25 _ q9 _ q30) (Tropic.Pack.spot (Nat.pow 23 10)) q88
                                                     have q92 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q19 _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q18 _
                                                       (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q18)))
                                                     have q94 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q25 10 q18 23 rfl rfl) (Classical.byContradiction q34)
                                                     have q98 := fun (q96 : Tropic.Good q7 true true q19) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q18) q96)
                                                     have q100 := fun (q91 : ¬Tropic.Cmp q7 q8 q19 q10) => have q93 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) q91 :);
                                                       have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q93 (Tropic.Pack.spot (Nat.pow 23 10)) q94 :);
                                                       (Tropic.Lin.finish q7 q25 true q19 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q95) 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q98 :)
                                                     have q104 := fun (q101 : Tropic.Good q7 false false q19) => have q102 := (@Iff.mpr _ (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 q10 q18) (Tropic.Step.of_zero _ _ true q101) :);
                                                       (@Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q7 q18 q10) (Slot.ell_lt s) q102 :)
                                                     have q105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) (Classical.byContradiction q100) q104
                                                       (Tropic.Mag.twoMark q7 q20)
                                                     have q108 := fun (q90 : Tropic.Cmp q7 q8 q9 q19) => have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) _ _
                                                       (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q90 (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q7 q20) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) q37 q41 _ (Tropic.Mag.plus _ _ _ _ q105 _ q106) (@Tropic.checked q7 q25 _ 23 rfl rfl) :);
                                                       (Tropic.Mag.finish _ _ q107 :)
                                                     have q109 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) q108
                                                     have q113 := fun (q81 : ¬Tropic.Cmp q7 q8 q9 q11) => have q110 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) q81 :);
                                                       have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q109 (Tropic.Pack.spot (Nat.pow 23 12)) q110 :);
                                                       (Tropic.Lin.finish q7 q25 false q9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))
                                                          (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q111) 0
                                                          (@Tropic.checked q7 q25 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q83) :)
                                                     have q114 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) (Classical.byContradiction q113)
                                                       (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q7 q20)
                                                     have q118 := fun (q115 : Tropic.Good q7 false false q11) => have q116 := (@Iff.mpr _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q9 q10) (Tropic.Step.of_zero _ _ true q115) :);
                                                       (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) q116 :)
                                                     have q122 := @Iff.mp _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 (Slot.t s) q20) (@And.right _ _ (@And.right _ _ hs))
                                                     have q123 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q7 q25 13 q21 23 rfl rfl) q122
                                                     have q127 := fun (q120 : ¬Tropic.Promo q7 true (Slot.t s) q20) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) q120 :);
                                                       have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q123 :);
                                                       have q125 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q25 _ _ _ (@Tropic.Lin.radd q7 q25 q21 _ (@Tropic.spot_intro q7 q25 13 q21 23 rfl rfl) q20 _
                                                       (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) _ _ q42 (@Tropic.Op.subRow q7 _ q20))) _ q124 :);
                                                       (Tropic.Lin.finish q7 q25 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 15)) q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                                                          (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 23 13))))) q125 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s)) :)
                                                     have q128 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127)
                                                     have q129 := Tropic.Mag.weak _ _ _ q8 _ _ q42 _ _ (Tropic.spot_intro q7 q25 14 q20 23 rfl rfl) q128 q45 (Tropic.Mag.twoMark q7 q20)
                                                     have q132 := fun (q36 : Tropic.Cmp q7 q8 q11 q14) => have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q25 12 q11 23 rfl rfl) _ _
                                                       (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) q36 q118 (Tropic.Mag.twoMark q7 q20) :); have q130 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q114) _
                                                       (Tropic.Mag.plus _ _ _ _ q119 _ q129) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q25 11 q10 23 rfl rfl) _ _
                                                       (Tropic.spot_intro q7 q25 8 q9 23 rfl rfl) q37 q41 _ (Tropic.Mag.plus _ _ _ _ q79 _ q130) (@Tropic.checked q7 q25 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :)
                                                     have q133 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q25 5 q14 23 rfl rfl) q132
                                                     have q134 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q133
                                                     have q135 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q31) _ q134
                                                     have q138 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q7 q25 _ (@Tropic.Lin.radd q7 q25 q16 _ (@Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) q15 _
                                                       (@Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) q13 _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) (@Tropic.Op.subRow q7 q13 q15)))
                                                     have q139 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                     have q140 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) q139
                                                     have q141 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) (Tropic.Op.maxY q7 q12 q15)
                                                     have q142 := Tropic.Lin.plus q7 q25 true q13 (Tropic.Pack.spot (Nat.pow 23 1)) q140 (Tropic.Pack.spot (Nat.pow 23 0)) q141
                                                     have q144 := fun (q137 : ¬Tropic.Good q7 true false q13) => Tropic.Lin.finish q7 q25 true q13 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q142) 0
                                                       (@Tropic.checked q7 q25 _ 23 rfl rfl) q137
                                                     have q146 := fun (q136 : Tropic.Promo q7 false q11 q13) => Tropic.Step.promo_sign _ _ _ _ q136 (Classical.byContradiction q144)
                                                     have q147 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl) q146
                                                     have q150 := @Iff.mp _ (Tropic.Good q7 true true q17) (Tropic.Op.leSub q7 q9 y) (@And.right _ _ hy)
                                                     have q151 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q25 7 q17 23 rfl rfl) q150
                                                     have q152 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q25 9 q19 23 rfl rfl) (Classical.byContradiction q64)
                                                     have q153 := Tropic.Lin.plus q7 q25 true q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q151 (Tropic.Pack.spot (Nat.pow 23 9)) q152
                                                     have q157 := fun (q155 : Tropic.Good q7 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                       (Tropic.Op.leSub q7 q9 q10) q155)
                                                     have q159 := fun (q5 : ¬Tropic.Cmp q7 q8 q11 (Tropic.Op.sub q7 q13 q12)) => have q148 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q25 6 _ 23 rfl rfl) q5 :);
                                                       have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q147 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q148 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ q135 _
                                                       (Tropic.Lin.plus _ _ _ _ _ q149 _ q153) :); (Tropic.Lin.finish q7 q25 true q11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro q7 _ 12 q11 23 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                      (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                                                                                                      (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                                                                                                      (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                                                                                                      (Tropic.Pack.spot (Nat.pow 23 9))))) q154 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q157 :)
                                                     have q160 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q159) q118
                                                     have q161 := Tropic.Step.of_zero _ q16 true (Tropic.Op.maxComp q7 q12 q15 q160)
                                                     have q162 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) q161
                                                     have q163 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15)
                                                     have q164 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) q163
                                                     have q165 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q164 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q162
                                                     have q166 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q25 0 q16 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q25 2 q13 23 rfl rfl)
                                                       (Tropic.Op.subRow q7 q13 q15)
                                                     have q167 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q166) _ q165
                                                     have q175 := fun (q1 : ¬AlmostLE q4 (Slot.mu s) y) => have q170 := (fun (q169 : ¬Tropic.Cmp q7 q4 q10 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q169) :); have q173 := (fun
                                                       (q168 : Tropic.Good q7 true true q13) => have q171 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q144) q168 :); (Tropic.Step.cmp_link _ _ _ _
                                                       (Classical.byContradiction q170) q41 q171 :) :); (Tropic.Lin.finish q7 q25 true q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 23 0))))) q167 0 (@Tropic.checked q7 q25 _ 23 rfl rfl) q173 :)
                                                     exact Classical.byContradiction q175))]
  exact sup_eq_right.mpr ((Hom.image_mono _ (u.ev hs hx)).trans (u.br hs ha))

include hp

/-- On bindings, row kernel reduces perfectly on double bar.
Double-bar slot binding stable under the cheap global branch action
(assuming canonical flight). -/
theorem row_sync {x y A} (hx : z.Wide x) (hy : z.Wide y) (ha : z.CheapB A)
    (f : z.FliesB s p .canon .canon A) :
    let T := (z.restrict U x).prod (z.restrict U y)
    let T₂ := (z.bind₂ U p x).prod (z.bind₂ U p y)
    z.red₂ p (T ⊓ (z.row s x y A).ker).zone = (T₂ ⊓ (z.row₂ s p x y A).ker).zone ∧
      (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p) ≤ z.knot₂ U s p := by
  intro T T₂
  let D := (T ⊓ (z.row s x y A).ker).zone
  let R := z.row₂ s p x y A
  have e : z.red₂ p T.zone = T₂.zone := by
    change z.Q.red p ((z.restrict U x).zone.prod (z.restrict U y).zone) =
      (z.onDouble p (z.restrict U x)).zone.prod (z.onDouble p (z.restrict U y)).zone
    rw [z.Q.red_prod,z.zone_onDouble,z.zone_onDouble]
  have i : z.red₂ p D ≤ (T₂ ⊓ R.ker).zone := by
    have k : z.red₂ p D ≤ T₂.zone := e ▸ z.Q.red_mono p inf_le_left
    refine le_inf k ?_
    have j := Hom.image_le.mp (z.breeze.emit₂_MM hs hp hx hy ha f)
    rw [← toll_ker] at j
    have l : z.red₂ p D ≤ z.red₂ p (z.MM s x y A) := by
      rw [← z.row_ker]
      exact z.Q.red_mono p inf_le_right
    intro _ a h
    rw [← Sub.view_mem (h := T₂.hi (k h))]
    exact j (Obj.mem_hull.mpr ⟨_,l h,_,rfl⟩)
  have im : R.image T₂ =
      (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p) ⊔ z.knot₂ U s p := by
    unfold R T₂ Plates.row₂
    rw [toll_image,u.ey₂_eq hs hp hx,u.ey₂_eq hs hp hy]
  have j : z.knot₂ U s p ≤ R.image T₂ := im ▸ le_sup_right
  have d₂ := codim_ker R T₂
  have d : T₂.zone.dim - (z.red₂ p D).dim = (z.knot₂ U s p).dim := by
    rw [← e,Chassis.red₂, Chassis.red₂, z.Q.dim_red_pos hp,z.Q.dim_red_pos hp,← mul_sub]
    unfold D T
    rw [codim_ker,u.row hs hx.width hy ha,u.dim_restrict hs.mu,(u.free_knot₂ hs hp).dim]
  refine ⟨Zone.eq_of_le_of_dim_ge i ?_, ?_⟩
  · linarith [Sub.dim_mono j]
  apply sup_eq_right.mp
  rw [← im]
  exact (Sub.eq_of_le_of_dim_ge j (by linarith [Zone.dim_mono i])).symm

theorem fly₂_branch {A} (ha : z.CheapB A) (f : z.FliesB s p .canon .canon A) :
    (z.air.fly₂ s p (z.atPrime p A)).image (z.knot₂ U s p) ≤ z.knot₂ U s p :=
  (u.row_sync hs hp z.wide_floor z.wide_floor ha f).2

end Sync
end OAI.NumberTheory.RankCircuits.Square
