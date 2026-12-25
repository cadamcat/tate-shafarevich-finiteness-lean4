-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Merge
public import OAI.NumberTheory.EllipticRank.Rebase.Upgrade

/-!
# Recover PriceN from mesh prices

As in OAI.NumberTheory.EllipticRank.Rebase.Upgrade: mesh a single representative column,
the whole row then fits at the same mesh point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

open ScaleSeq

namespace Plates

private theorem buyer (z : Params) {n} (A : Fin (n+1) → z.branch)
    (ok : ∀ i, z.OkB (A i)) (ht : ∀ i, z.htB (A i) ≤ 0) :
    ∃ j, ∀ c, z.Buys c (z.booked (A j)) → ∀ i, z.Buys c (z.booked (A i)) := by
  by_cases h : ∀ i, z.booked (A i) = 0
  · exact ⟨0, fun _ _ i => .inl (h i)⟩
  obtain ⟨j,jne⟩ := not_forall.mp h
  refine ⟨j,?_⟩
  intro c b i
  obtain ⟨B,_,d,_,w⟩ := Or.resolve_left b jne
  exact .inr ⟨_, rfl,d,ok i, le_trans (by gcongr; exact (ht i).trans (z.htB_nonneg B)) w⟩

set_option maxHeartbeats 4000000 in
theorem upgradeN (z : Plates true) [Pages z] (G : z.G = SlackS 600000000)
    (sharp : z.sharp = EjS 54) (r : z.roomy = false) (u : z.unit = 1)
    {q n} (net : z.Net q) (sale : MeshSaleN z n q) :
    PriceN z n := by
  intro s x y A hs hm hx hy d ok ht h
  obtain ⟨i,b⟩ := buyer z.toParams A ok ht
  have w : z.Wants s x y (z.booked (A i)) :=
    .inr ⟨_,rfl,d,ok i,by rwa [le_antisymm (ht i) (z.htB_nonneg _),add_zero]⟩
  obtain ⟨j,p,xx,yy,wx,wy,a⟩ := net.fills G sharp r hs hx hy hm w
  let c : Quote := q.ask j
  let B := fun i => z.booked (A i)
  change z.Peer s c.s at p
  change x =ₐ[z.G.v] c.x at xx
  change y =ₐ[z.G.v] c.y at yy
  have hc : z.Live c.s := (net.1 j).1
  change z.Wide c.y at wy
  have qMM : z.MMN s x y B = z.MMN c.s c.x c.y B := by
    refine z.MMN_congr (z.ev_surj hs hy.1 (by (set_option backward.isDefEq.respectTransparency false in
                                               let qq2 := z.toParams
                                               let qq3 := qq2.toSettings
                                               let qq4 := Scale.v qq3.G
                                               have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                               let qq8 := Tropic.Step.two qq7
                                               let qq9 := Params.floorWide qq2
                                               let qq10 := Tropic.Step.one qq7
                                               let qq11 := Tropic.Op.sub qq7 qq9 qq10
                                               let qq12 := max (Slot.mu s - y) 0
                                               let qq13 := Tropic.Step.zero qq7
                                               let qq14 := HB.ell (Slot.I s)
                                               let qq15 := Tropic.Op.sub qq7 qq10 qq14
                                               let qq16 := Params.slotCap qq2
                                               have qq17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let qq18 : (Tropic.Basis qq7) := { base := 23, env := Tropic.fork qq7 10 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => Tropic.Op.sub qq7 qq12 qq13) fun h => qq13)
                                                                                    (Tropic.fork qq7 2 (fun h => qq12) (Tropic.fork qq7 3 (fun h => Slot.mu s - y) fun h => y))) (Tropic.fork qq7 7 (Tropic.fork qq7 5 (fun h =>
                                                                                    Slot.t s * Slot.ell s) (Tropic.fork qq7 6 (fun h => Tropic.Op.sub qq7 qq12 (Slot.mu s - y)) fun h => Tropic.Op.sub qq7 qq9 y)) (Tropic.fork qq7 8 (fun h =>
                                                                                    qq9) (Tropic.fork qq7 9 (fun h => qq15) fun h => qq14)))) (Tropic.fork qq7 15 (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => qq10) fun h => qq11)
                                                 (Tropic.fork qq7 13 (fun h => Tropic.Op.sub qq7 (Slot.t s) qq16) (Tropic.fork qq7 14 (fun h => qq16) fun h => Slot.t s))) (Tropic.fork qq7 18 (Tropic.fork qq7 16 (fun h =>
                                                 Tropic.Step.cost qq7 qq16) (Tropic.fork qq7 17 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => 2)) (Tropic.fork qq7 19 (fun h => Tropic.Op.sub qq7 (Scale.v ⊥) 2)
                                                 (Tropic.fork qq7 20 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))))) }
                                               have qq19 := Tropic.spot_intro qq7 qq18 3 (Slot.mu s - y) 23 rfl rfl
                                               have qq20 := Tropic.spot_intro qq7 qq18 5 (Slot.t s * Slot.ell s) 23 rfl rfl
                                               have qq21 := Tropic.Lin.radd _ _ _ _ qq19 _ _ (Tropic.spot_intro qq7 qq18 4 y 23 rfl rfl) _ _ qq20 (Tropic.Op.subRow qq7 (Slot.t s * Slot.ell s) y)
                                               have qq22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq7 qq18 6 _ 23 rfl rfl) _ _ qq19 _ _ (Tropic.spot_intro qq7 qq18 2 qq12 23 rfl rfl) (Tropic.Op.subRow qq7 qq12 (Slot.mu s - y))
                                               have qq23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq21) _ qq22
                                               have qq24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq18 _ (@Tropic.Lin.radd qq7 qq18 qq15 _ (@Tropic.spot_intro qq7 qq18 9 qq15 23 rfl rfl) qq14 _
                                                 (@Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) qq10 _ (@Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) (@Tropic.Op.subRow qq7 qq10 qq14))) _ (@Tropic.Lin.rzNeg qq7 qq18 _
                                                 (@Tropic.Lin.radd qq7 qq18 qq11 _ (@Tropic.spot_intro qq7 qq18 12 qq11 23 rfl rfl) qq10 _ (@Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) qq9 _ (@Tropic.spot_intro qq7 qq18 8 qq9 23 rfl rfl)
                                                 (@Tropic.Op.subRow qq7 qq9 qq10)))
                                               have qq25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq18 _ _ (@Tropic.spot_intro qq7 qq18 7 _ 23 rfl rfl) y _ (Tropic.spot_intro qq7 qq18 4 y 23 rfl rfl) qq9 _
                                                 (@Tropic.spot_intro qq7 qq18 8 qq9 23 rfl rfl) (@Tropic.Op.subRow qq7 qq9 y)) _ qq24
                                               have qq26 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq23 _ qq25)
                                               have qq29 := fun (qq27 : ¬Tropic.Good qq7 true false qq14) => @Iff.mp (0 < qq14) (¬Tropic.Good qq7 true true qq14) (Tropic.Op.ltNot qq7 qq13 qq14) (HB.ell_pos (Slot.I s))
                                                 (Tropic.Step.sign_cover _ _ qq27)
                                               have qq30 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) (Classical.byContradiction qq29)
                                               have qq32 := @Iff.mp _ (¬Tropic.Cmp qq7 qq16 qq9 qq10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                               let qq33 := Scale.v qq3.u
                                               let qq34 := qq3.bar
                                               have qq35 := @Iff.mp _ (¬Tropic.Cmp qq7 qq33 qq34 qq10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq3)))
                                               have qq36 := Tropic.Step.cmp_link qq7 (Scale.v qq3.r) qq34 qq10 (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq35)
                                               have qq37 := Tropic.spot_intro qq7 qq18 15 (Slot.t s) 23 rfl rfl
                                               have qq40 := fun (qq38 : Tropic.Good qq7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq7 true true (Slot.t s)) (Tropic.Op.ltNot qq7 qq13 (Slot.t s)) (Slot.t_pos s)
                                                 (Tropic.Step.of_zero qq7 (Slot.t s) true qq38)
                                               have qq43 := fun (qq41 : Tropic.Good qq7 false false qq14) => @Iff.mp (0 < qq14) (¬Tropic.Good qq7 true true qq14) (Tropic.Op.ltNot qq7 qq13 qq14) (HB.ell_pos (Slot.I s))
                                                 (Tropic.Step.of_zero qq7 qq14 true qq41)
                                               have qq44 := Tropic.Step.prod_nz qq7 (Slot.t s) qq14 (Slot.t s * Slot.ell s) rfl qq40 qq43
                                               have qq45 := Tropic.Mag.ofMul _ _ _ _ qq37 _ _ (Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) _ _ qq20 rfl qq44
                                               have qq46 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq18 16 _ 23 rfl rfl) (Tropic.Mag.rootMark qq7 qq16)
                                               have qq47 := Tropic.Mag.ofUnit _ _ qq16 _ qq45
                                               have qq48 := @Iff.mp _ (¬Tropic.Cmp qq7 qq33 qq16 qq10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                               have qq49 := Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq18 14 qq16 23 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq18 16 _ 23 rfl rfl) (Tropic.Step.cost_lb qq7 qq16)
                                                 (Tropic.Step.cmp_z _ _ _ _ qq48) (Tropic.Mag.twoMark qq7 qq16)
                                               have qq50 := Tropic.spot_intro qq7 qq18 17 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                               have qq52 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq18 18 2 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) _ _ (Tropic.Op.castRow qq7 2)
                                               have qq53 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq7 qq18 _ (@Tropic.Lin.radd qq7 qq18 qq15 _ (@Tropic.spot_intro qq7 qq18 9 qq15 23 rfl rfl) qq14 _
                                                 (Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) (@Tropic.Op.subRow qq7 qq10 qq14))) 2
                                               have qq54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq18 _ (@Tropic.Lin.radd qq7 qq18 _ _ (@Tropic.spot_intro qq7 qq18 19 _ 23 rfl rfl) _ _
                                                 (Tropic.spot_intro qq7 qq18 18 2 23 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq18 20 _ 23 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ (@Tropic.Lin.radd qq7 qq18 _ _
                                                 (@Tropic.spot_intro qq7 qq18 21 _ 23 rfl rfl) _ _ qq50 _ _ (@Tropic.spot_intro qq7 qq18 20 _ 23 rfl rfl) (@Tropic.Op.subRow qq7 _ _))
                                               have qq55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq52 _ qq53) _ qq54
                                               have qq58 := fun (qq56 : ¬Tropic.Good qq7 true false qq15) => @Iff.mp (qq14 < 1) _ (Tropic.Op.ltNot qq7 qq14 qq10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq7 qq10 qq14)
                                                 (@Tropic.Step.sign_cover qq7 qq15 qq56))
                                               have qq59 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ (Tropic.spot_intro qq7 qq18 9 qq15 23 rfl rfl) (Classical.byContradiction qq58)
                                               have qq60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) qq59 2
                                               have qq61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq14 _ qq55) _ qq60
                                               have qq62 := Tropic.spot_intro qq7 qq18 19 (Tropic.Op.sub qq7 (Scale.v ⊥) 2) 23 rfl rfl
                                               have qq63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) Scale.v_bot)
                                               have qq64 := Tropic.spot_intro qq7 qq18 21 (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                               have qq65 := Tropic.Op.eqSub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                               have qq66 := @Iff.mp _ (Tropic.Good qq7 false false (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) qq65 rfl
                                               have qq67 := Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq64 (Tropic.Step.of_zero _ _ true qq66)
                                               have qq71 := fun (qq51 : ¬Tropic.Promo qq7 true qq14 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have qq68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 17))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq50 qq51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) qq67 :); have qq69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                 (Nat.pow 23 19)) (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq62 qq63) _ qq68 :);
                                                 (Tropic.Lin.finish qq7 qq18 true qq14 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 2))) (Tropic.Pack.times
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) 2))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 23 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))))
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21)))))) (Tropic.Lin.plus _ _ _ _ _ qq61 _ qq69) 1 (@Tropic.checked qq7 qq18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq13 qq14)
                                                 (HB.ell_pos (Slot.I s))) :)
                                               have qq72 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq71)
                                               have qq73 := Tropic.Mag.weak _ _ _ qq8 _ _ qq50 _ _ (Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                 (Tropic.Step.cmp_link _ qq8 _ _ qq72 qq43) (Tropic.Mag.twoMark qq7 qq16)
                                               have qq74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq47 _ qq46) _ (Tropic.Mag.plus _ _ _ _ qq49 _ qq73)
                                               have qq75 := Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) _ _ qq50 qq72 qq43 (Tropic.Mag.twoMark qq7 qq16)
                                               have qq78 := @Iff.mp _ (¬Tropic.Cmp qq7 qq33 qq9 qq10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
                                               have qq82 := fun (qq77 : Tropic.Cmp qq7 qq8 qq9 qq14) => have qq79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 8 qq9 23 rfl rfl) _ _
                                                 (Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) qq77 (Tropic.Step.cmp_z _ _ _ _ qq78) (Tropic.Mag.twoMark qq7 qq16) :); have qq80 := (Tropic.Mag.plus _ _ _ _ qq73 _
                                                 (Tropic.Mag.plus _ _ _ _ qq75 _ qq79) :); have qq81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) _ _
                                                 (Tropic.spot_intro qq7 qq18 8 qq9 23 rfl rfl) qq32 qq36 _ qq80 (@Tropic.checked qq7 qq18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq81 :)
                                               have qq83 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) qq82
                                               have qq84 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq18 _ qq9 _ qq24) (Tropic.Pack.spot (Nat.pow 23 10)) qq83
                                               have qq87 := Tropic.Lin.ofZero _ _ true qq15 _ (@Tropic.Lin.rzNeg qq7 qq18 _ (@Tropic.Lin.radd qq7 qq18 qq15 _ (Tropic.spot_intro qq7 qq18 9 qq15 23 rfl rfl) qq14 _
                                                 (Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) (@Tropic.Op.subRow qq7 qq10 qq14)))
                                               have qq89 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (Tropic.spot_intro qq7 qq18 10 qq14 23 rfl rfl) (Classical.byContradiction qq29)
                                               have qq93 := fun (qq91 : Tropic.Good qq7 true true qq15) => @Iff.mp (qq14 < 1) _ (Tropic.Op.ltNot qq7 qq14 qq10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq7 qq10 qq14) qq91)
                                               have qq95 := fun (qq86 : ¬Tropic.Cmp qq7 qq8 qq15 qq10) => have qq88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) qq86 :);
                                                 have qq90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) qq88 (Tropic.Pack.spot (Nat.pow 23 10)) qq89 :);
                                                 (Tropic.Lin.finish qq7 qq18 true qq15 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro qq7 qq18 9 qq15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ qq87 _ qq90) 0 (@Tropic.checked qq7 qq18 _ 23 rfl rfl) qq93 :)
                                               have qq99 := fun (qq96 : Tropic.Good qq7 false false qq15) => have qq97 := (@Iff.mpr _ (Tropic.Good qq7 true true qq15) (Tropic.Op.leSub qq7 qq10 qq14) (Tropic.Step.of_zero _ _ true qq96) :);
                                                 (@Iff.mp (qq14 < 1) _ (Tropic.Op.ltNot qq7 qq14 qq10) (Slot.ell_lt s) qq97 :)
                                               have qq100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 9 qq15 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) (Classical.byContradiction qq95) qq99
                                                 (Tropic.Mag.twoMark qq7 qq16)
                                               have qq103 := fun (qq85 : Tropic.Cmp qq7 qq8 qq9 qq15) => have qq101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 8 qq9 23 rfl rfl) _ _
                                                 (Tropic.spot_intro qq7 qq18 9 qq15 23 rfl rfl) qq85 (Tropic.Step.cmp_z _ _ _ _ qq78) (Tropic.Mag.twoMark qq7 qq16) :); have qq102 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 8 qq9 23 rfl rfl) qq32 qq36 _ (Tropic.Mag.plus _ _ _ _ qq100 _ qq101)
                                                 (@Tropic.checked qq7 qq18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq102 :)
                                               have qq104 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq18 9 qq15 23 rfl rfl) qq103
                                               have qq108 := fun (qq76 : ¬Tropic.Cmp qq7 qq8 qq9 qq11) => have qq105 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq18 12 qq11 23 rfl rfl) qq76 :);
                                                 have qq106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) qq104 (Tropic.Pack.spot (Nat.pow 23 12)) qq105 :);
                                                 (Tropic.Lin.finish qq7 qq18 false qq9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro qq7 qq18 8 qq9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))
                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))
                                                    (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ qq84 _ qq106) 0
                                                    (@Tropic.checked qq7 qq18 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq78) :)
                                               have qq109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 8 qq9 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 12 qq11 23 rfl rfl) (Classical.byContradiction qq108)
                                                 (Tropic.Step.cmp_z _ _ _ _ qq78) (Tropic.Mag.twoMark qq7 qq16)
                                               have qq113 := fun (qq110 : Tropic.Good qq7 false false qq11) => have qq111 := (@Iff.mpr _ (Tropic.Good qq7 true true qq11) (Tropic.Op.leSub qq7 qq9 qq10)
                                                 (Tropic.Step.of_zero _ _ true qq110) :); (@Iff.mp (1 < qq9) _ (Tropic.Op.ltNot qq7 qq10 qq9) (And.left (Params.gaps_floorWide qq2)) qq111 :)
                                               have qq117 := Tropic.spot_intro qq7 qq18 13 (Tropic.Op.sub qq7 (Slot.t s) qq16) 23 rfl rfl
                                               have qq118 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 (Slot.t s) qq16)) (Tropic.Op.leSub qq7 (Slot.t s) qq16) (@And.right _ _ (@And.right _ _ hs))
                                               have qq119 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq117 qq118
                                               have qq123 := fun (qq115 : ¬Tropic.Promo qq7 true (Slot.t s) qq16) => have qq116 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 14 qq16 23 rfl rfl) qq115 :);
                                                 have qq120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) qq116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) qq119 :);
                                                 have qq121 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq18 _ _ _ (@Tropic.Lin.radd qq7 qq18 _ _ (@Tropic.spot_intro qq7 qq18 13 _ 23 rfl rfl) qq16 _
                                                 (Tropic.spot_intro qq7 qq18 14 qq16 23 rfl rfl) _ _ qq37 (@Tropic.Op.subRow qq7 _ qq16))) _ qq120 :);
                                                 (Tropic.Lin.finish qq7 qq18 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 15)) qq37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                                                    (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 23 13))))) qq121 0 (@Tropic.checked qq7 qq18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq13 (Slot.t s)) (Slot.t_pos s)) :)
                                               have qq124 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq123)
                                               have qq125 := Tropic.Mag.weak _ _ _ qq8 _ _ qq37 _ _ (Tropic.spot_intro qq7 qq18 14 qq16 23 rfl rfl) qq124 qq40 (Tropic.Mag.twoMark qq7 qq16)
                                               have qq128 := fun (qq31 : Tropic.Cmp qq7 qq8 qq11 (Slot.t s * Slot.ell s)) => have qq114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 12 qq11 23 rfl rfl) _ _ qq20 qq31 qq113
                                                 (Tropic.Mag.twoMark qq7 qq16) :); have qq126 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq75 _ qq109) _ (Tropic.Mag.plus _ _ _ _ qq114 _ qq125) :);
                                                 have qq127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 11 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq18 8 qq9 23 rfl rfl) qq32 qq36 _
                                                 (Tropic.Mag.plus _ _ _ _ qq74 _ qq126) (@Tropic.checked qq7 qq18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq127 :)
                                               have qq129 := Tropic.Lin.ofSmall _ _ true _ true _ _ qq20 qq128
                                               have qq130 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) qq30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) qq129
                                               have qq133 := Tropic.Lin.ofZero _ _ true qq12 _ (@Tropic.Lin.rzNeg qq7 qq18 _ (@Tropic.Lin.radd qq7 qq18 _ _ (@Tropic.spot_intro qq7 qq18 0 _ 23 rfl rfl) qq13 _
                                                 (@Tropic.spot_intro qq7 qq18 1 qq13 23 rfl rfl) qq12 _ (Tropic.spot_intro qq7 qq18 2 qq12 23 rfl rfl) (@Tropic.Op.subRow qq7 qq12 qq13)))
                                               have qq134 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq13)
                                               have qq135 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq7 qq18 1 qq13 23 rfl rfl) qq134
                                               have qq136 := Tropic.Lin.ofGood _ _ true qq12 false _ _ (@Tropic.spot_intro qq7 qq18 0 _ 23 rfl rfl) (Tropic.Op.maxY qq7 (Slot.mu s - y) qq13)
                                               have qq137 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) qq135 (Tropic.Pack.spot (Nat.pow 23 0)) qq136
                                               have qq139 := fun (qq132 : ¬Tropic.Good qq7 true false qq12) => Tropic.Lin.finish qq7 qq18 true qq12 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro qq7 qq18 2 qq12 23 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ qq133 _ qq137) 0
                                                 (@Tropic.checked qq7 qq18 _ 23 rfl rfl) qq132
                                               have qq141 := fun (qq131 : Tropic.Promo qq7 false qq11 qq12) => Tropic.Step.promo_sign _ _ _ _ qq131 (Classical.byContradiction qq139)
                                               have qq142 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq18 2 qq12 23 rfl rfl) qq141
                                               have qq145 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq7 qq18 9 qq15 23 rfl rfl) (Classical.byContradiction qq58)
                                               have qq146 := Tropic.spot_intro qq7 qq18 7 (Tropic.Op.sub qq7 qq9 y) 23 rfl rfl
                                               have qq147 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq9 y)) (Tropic.Op.leSub qq7 qq9 y) (@And.right _ _ hy)
                                               have qq148 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq146 qq147) (Tropic.Pack.spot (Nat.pow 23 9)) qq145
                                               have qq152 := fun (qq150 : Tropic.Good qq7 true true qq11) => @Iff.mp (1 < qq9) _ (Tropic.Op.ltNot qq7 qq10 qq9) (And.left (Params.gaps_floorWide qq2)) (@Iff.mpr _ _
                                                 (Tropic.Op.leSub qq7 qq9 qq10) qq150)
                                               have qq154 := fun (qq5 : ¬Tropic.Cmp qq7 qq8 qq11 (Tropic.Op.sub qq7 qq12 (Slot.mu s - y))) => have qq143 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                 (@Tropic.spot_intro qq7 qq18 6 _ 23 rfl rfl) qq5 :); have qq144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) qq142 (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 6))) qq143 :); have qq149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq130) _ (Tropic.Lin.plus _ _ _ _ _ qq144 _ qq148) :);
                                                 (Tropic.Lin.finish qq7 qq18 true qq11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro qq7 _ 12 qq11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 23 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 9))))) qq149 0
                                                    (@Tropic.checked qq7 qq18 _ 23 rfl rfl) qq152 :)
                                               have qq155 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq154) qq113
                                               have qq156 := Tropic.Step.of_zero _ (Tropic.Op.sub qq7 qq12 qq13) true (Tropic.Op.maxComp qq7 (Slot.mu s - y) qq13 qq155)
                                               have qq157 := Tropic.spot_intro qq7 qq18 0 (Tropic.Op.sub qq7 qq12 qq13) 23 rfl rfl
                                               have qq158 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq13)
                                               have qq159 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq7 qq18 1 qq13 23 rfl rfl) qq158
                                               have qq160 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) qq159 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
                                                 (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq157 qq156)
                                               have qq161 := Tropic.Lin.ofZero _ _ true qq12 _ (@Tropic.Lin.radd qq7 qq18 _ _ qq157 qq13 _ (Tropic.spot_intro qq7 qq18 1 qq13 23 rfl rfl) qq12 _ (Tropic.spot_intro qq7 qq18 2 qq12 23 rfl rfl)
                                                 (@Tropic.Op.subRow qq7 qq12 qq13))
                                               have qq169 := fun (qq1 : ¬AlmostLE qq4 (Slot.mu s) y) => have qq164 := (fun (qq163 : ¬Tropic.Cmp qq7 qq4 qq10 qq12) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq163) :); have qq167 := (fun
                                                 (qq162 : Tropic.Good qq7 true true qq12) => have qq165 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction qq139) qq162 :); (Tropic.Step.cmp_link _ _ _ _
                                                 (Classical.byContradiction qq164) qq36 qq165 :) :); (Tropic.Lin.finish qq7 qq18 true qq12 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ qq161 _ qq160) 0 (@Tropic.checked qq7 qq18 _ 23 rfl rfl) qq167 :)
                                               exact Classical.byContradiction qq169))) (z.ev_surj hc wy.1 (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                let qq2 := z.toParams
                                                                                                                let qq3 := qq2.toSettings
                                                                                                                let qq4 := Scale.v qq3.G
                                                                                                                have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                                                                                                let qq8 := Params.floorWide qq2
                                                                                                                let qq9 := Tropic.Step.one qq7
                                                                                                                let qq10 := Tropic.Op.sub qq7 qq8 qq9
                                                                                                                let qq11 := Slot.t (Quote.s c)
                                                                                                                have qq12 := Tropic.Op.subRow qq7 (qq11 * Slot.ell (Quote.s c)) (Quote.y c)
                                                                                                                let qq13 := max (Slot.mu (Quote.s c) - Quote.y c) 0
                                                                                                                let qq14 := Tropic.Op.sub qq7 qq13 (Slot.mu (Quote.s c) - Quote.y c)
                                                                                                                let qq15 := HB.ell (Slot.I (Quote.s c))
                                                                                                                let qq16 := Tropic.Op.sub qq7 qq9 qq15
                                                                                                                let qq17 := Params.slotCap qq2
                                                                                                                have qq18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                let qq19 := Tropic.Step.zero qq7
                                                                                                                let qq20 : (Tropic.Basis qq7) := { base := 27, env := Tropic.fork qq7 11 (Tropic.fork qq7 5 (Tropic.fork qq7 2
                                                                                                                                                     (Tropic.fork qq7 0 (fun h => y - Quote.y c) (Tropic.fork qq7 1 (fun h => qq9) fun h =>
                                                                                                                                                     qq8)) (Tropic.fork qq7 3 (fun h => qq10) (Tropic.fork qq7 4 (fun h => Slot.mu
                                                                                                                                                     (Quote.s c) - Quote.y c) fun h => Quote.y c))) (Tropic.fork qq7 8 (Tropic.fork qq7 6
                                                                                                                                                     (fun h => qq11 * Slot.ell (Quote.s c)) (Tropic.fork qq7 7 (fun h => qq14) fun h => qq13))
                                                                                                                                                     (Tropic.fork qq7 9 (fun h => Tropic.Op.sub qq7 qq8 y) (Tropic.fork qq7 10 (fun h => y)
                                                                                                                                                     fun h => qq16)))) (Tropic.fork qq7 17 (Tropic.fork qq7 14 (Tropic.fork qq7 12 (fun h =>
                                                                                                                  qq15) (Tropic.fork qq7 13 (fun h => Tropic.Op.sub qq7 qq11 qq17) fun h => qq17)) (Tropic.fork qq7 15 (fun h => qq11)
                                                                                                                  (Tropic.fork qq7 16 (fun h => Tropic.Step.cost qq7 qq17) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1))))
                                                                                                                  (Tropic.fork qq7 20 (Tropic.fork qq7 18 (fun h => 2) (Tropic.fork qq7 19 (fun h => Tropic.Op.sub qq7 (Scale.v ⊥) 2) fun h =>
                                                                                                                  Scale.v ⊥)) (Tropic.fork qq7 21 (fun h => Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))
                                                                                                                  (Tropic.fork qq7 22 (fun h => Tropic.Op.sub qq7 qq13 qq19) fun h => qq19)))) }
                                                                                                                have qq21 := Tropic.spot_intro qq7 qq20 4 (Slot.mu (Quote.s c) - Quote.y c) 27 rfl rfl
                                                                                                                have qq22 := Tropic.spot_intro qq7 qq20 5 (Quote.y c) 27 rfl rfl
                                                                                                                have qq23 := Tropic.spot_intro qq7 qq20 6 (qq11 * Slot.ell (Quote.s c)) 27 rfl rfl
                                                                                                                have qq24 := Tropic.Lin.radd _ _ _ _ qq21 _ _ qq22 _ _ qq23 qq12
                                                                                                                have qq25 := Tropic.Op.subRow qq7 qq13 (Slot.mu (Quote.s c) - Quote.y c)
                                                                                                                have qq26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq20 7 qq14 27 rfl rfl) _ _ qq21 _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 8 qq13 27 rfl rfl) qq25
                                                                                                                have qq27 := Tropic.Lin.rzPlus _ _ _ qq26 _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 9 _ 27 rfl rfl) y _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 10 y 27 rfl rfl) qq8 _ (@Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl)
                                                                                                                  (@Tropic.Op.subRow qq7 qq8 y))
                                                                                                                have qq28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq24) _ qq27
                                                                                                                have qq29 := Tropic.spot_intro qq7 qq20 0 (y - Quote.y c) 27 rfl rfl
                                                                                                                have qq30 := Tropic.Lin.radd _ _ _ _ qq29 _ _ qq22 _ _ (Tropic.spot_intro qq7 qq20 10 y 27 rfl rfl) (Tropic.Op.subRow qq7 y
                                                                                                                  (Quote.y c))
                                                                                                                have qq31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 qq16 _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 11 qq16 27 rfl rfl) qq15 _ (@Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl) qq9 _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) (@Tropic.Op.subRow qq7 qq9 qq15))) _ (@Tropic.Lin.rzNeg qq7 qq20 _
                                                                                                                  (@Tropic.Lin.radd qq7 qq20 qq10 _ (@Tropic.spot_intro qq7 qq20 3 qq10 27 rfl rfl) qq9 _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) qq8 _ (@Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl)
                                                                                                                  (@Tropic.Op.subRow qq7 qq8 qq9)))
                                                                                                                have qq32 := Tropic.Lin.rzPlus _ _ _ qq28 _ (Tropic.Lin.rzPlus _ _ _ qq30 _ qq31)
                                                                                                                have qq35 := fun (qq33 : ¬Tropic.Good qq7 true false qq15) => @Iff.mp (0 < qq15) (¬Tropic.Good qq7 true true qq15)
                                                                                                                  (Tropic.Op.ltNot qq7 qq19 qq15) (HB.ell_pos (Slot.I (Quote.s c))) (Tropic.Step.sign_cover _ _ qq33)
                                                                                                                have qq36 := Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl) (Classical.byContradiction qq35)
                                                                                                                have qq37 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq10 _ qq32) (Tropic.Pack.spot (Nat.pow 27 12)) qq36
                                                                                                                let qq39 := Tropic.Step.two qq7
                                                                                                                have qq40 := @Iff.mp _ (¬Tropic.Cmp qq7 qq17 qq8 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                                                                                let qq41 := Scale.v qq3.u
                                                                                                                let qq42 := qq3.bar
                                                                                                                have qq43 := @Iff.mp _ (¬Tropic.Cmp qq7 qq41 qq42 qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq3)))
                                                                                                                have qq44 := Tropic.Step.cmp_link qq7 (Scale.v qq3.r) qq42 qq9 (@And.right _ _ (@Settings.on_r qq3))
                                                                                                                  (Tropic.Step.cmp_z _ _ _ _ qq43)
                                                                                                                have qq47 := fun (qq45 : Tropic.Good qq7 false false qq11) => @Iff.mp (0 < qq11) (¬Tropic.Good qq7 true true qq11)
                                                                                                                  (Tropic.Op.ltNot qq7 qq19 qq11) (Slot.t_pos (Quote.s c)) (Tropic.Step.of_zero qq7 qq11 true qq45)
                                                                                                                have qq50 := fun (qq48 : Tropic.Good qq7 false false qq15) => @Iff.mp (0 < qq15) (¬Tropic.Good qq7 true true qq15)
                                                                                                                  (Tropic.Op.ltNot qq7 qq19 qq15) (HB.ell_pos (Slot.I (Quote.s c))) (Tropic.Step.of_zero qq7 qq15 true qq48)
                                                                                                                have qq51 := Tropic.Step.prod_nz qq7 qq11 qq15 (qq11 * Slot.ell (Quote.s c)) rfl qq47 qq50
                                                                                                                have qq52 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq20 15 qq11 27 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl) _ _ qq23 rfl qq51
                                                                                                                have qq53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq20 16 _ 27 rfl rfl) (Tropic.Mag.rootMark qq7 qq17)
                                                                                                                have qq54 := Tropic.Mag.ofUnit _ _ qq17 _ qq52
                                                                                                                have qq55 := @Iff.mp _ (¬Tropic.Cmp qq7 qq41 qq17 qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                                                                                have qq56 := Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq7 qq20 14 qq17 27 rfl rfl) _ _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 16 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq17) (Tropic.Step.cmp_z _ _ _ _ qq55)
                                                                                                                  (Tropic.Mag.twoMark qq7 qq17)
                                                                                                                have qq57 := Tropic.spot_intro qq7 qq20 17 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 27 rfl rfl
                                                                                                                have qq59 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq20 18 2 27 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) _ _ (Tropic.Op.castRow qq7 2)
                                                                                                                have qq60 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 qq16 _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 11 qq16 27 rfl rfl) qq15 _ (Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl) qq9 _
                                                                                                                  (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) (@Tropic.Op.subRow qq7 qq9 qq15))) 2
                                                                                                                have qq61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 _ _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 19 _ 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 18 2 27 rfl rfl) _ _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 20 _ 27 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ (@Tropic.Lin.radd qq7 qq20 _ _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 21 _ 27 rfl rfl) _ _ qq57 _ _ (@Tropic.spot_intro qq7 qq20 20 _ 27 rfl rfl)
                                                                                                                  (@Tropic.Op.subRow qq7 _ _))
                                                                                                                have qq62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq59 _ qq60) _ qq61
                                                                                                                have qq65 := fun (qq63 : ¬Tropic.Good qq7 true false qq16) => @Iff.mp (qq15 < 1) _ (Tropic.Op.ltNot qq7 qq15 qq9) (Slot.ell_lt
                                                                                                                  (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq7 qq9 qq15) (@Tropic.Step.sign_cover qq7 qq16 qq63))
                                                                                                                have qq66 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ (Tropic.spot_intro qq7 qq20 11 qq16 27 rfl rfl) (Classical.byContradiction qq65)
                                                                                                                have qq67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 11)) qq66 2
                                                                                                                have qq68 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq15 _ qq62) _ qq67
                                                                                                                have qq69 := Tropic.spot_intro qq7 qq20 19 (Tropic.Op.sub qq7 (Scale.v ⊥) 2) 27 rfl rfl
                                                                                                                have qq70 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) Scale.v_bot)
                                                                                                                have qq71 := Tropic.spot_intro qq7 qq20 21 (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v
                                                                                                                  (Scale.of 2 Scale.instBot._proof_1))) 27 rfl rfl
                                                                                                                have qq72 := Tropic.Op.eqSub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                                                                                have qq73 := @Iff.mp _ (Tropic.Good qq7 false false (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v
                                                                                                                  (Scale.of 2 Scale.instBot._proof_1)))) qq72 rfl
                                                                                                                have qq74 := Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq71 (Tropic.Step.of_zero _ _ true qq73)
                                                                                                                have qq78 := fun (qq58 : ¬Tropic.Promo qq7 true qq15 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) =>
                                                                                                                  have qq75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))
                                                                                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq57 qq58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) qq74 :);
                                                                                                                  have qq76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 19))
                                                                                                                  (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq69 qq70) _ qq75 :);
                                                                                                                  (Tropic.Lin.finish qq7 qq20 true qq15 true (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2)))
                                                                                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) 2)) (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19)) (Tropic.Pack.spot
                                                                                                                     (Nat.pow 27 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 27 20)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 11)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                     (Nat.pow 27 19)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap
                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 21)))))) (Tropic.Lin.plus _ _ _ _ _ qq68 _ qq76) 1 (@Tropic.checked qq7 qq20 _ 27 rfl rfl)
                                                                                                                     (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq19 qq15) (HB.ell_pos (Slot.I (Quote.s c)))) :)
                                                                                                                have qq79 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq78)
                                                                                                                have qq80 := Tropic.Mag.weak _ _ _ qq39 _ _ qq57 _ _ (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) (@And.left _ _
                                                                                                                  (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ qq39 _ _ qq79 qq50) (Tropic.Mag.twoMark qq7 qq17)
                                                                                                                have qq81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq54 _ qq53) _ (Tropic.Mag.plus _ _ _ _ qq56 _ qq80)
                                                                                                                have qq82 := Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl) _ _ qq57 qq79 qq50
                                                                                                                  (Tropic.Mag.twoMark qq7 qq17)
                                                                                                                have qq85 := @Iff.mp _ (¬Tropic.Cmp qq7 qq41 qq8 qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                  (@Params.gaps_floorWide qq2)))
                                                                                                                have qq89 := fun (qq84 : Tropic.Cmp qq7 qq39 qq8 qq15) => have qq86 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl) qq84
                                                                                                                  (Tropic.Step.cmp_z _ _ _ _ qq85) (Tropic.Mag.twoMark qq7 qq17) :); have qq87 := (Tropic.Mag.plus _ _ _ _ qq80 _
                                                                                                                  (Tropic.Mag.plus _ _ _ _ qq82 _ qq86) :); have qq88 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl) qq40 qq44 _ qq87
                                                                                                                  (@Tropic.checked qq7 qq20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq88 :)
                                                                                                                have qq90 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl) qq89
                                                                                                                have qq91 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq20 _ qq8 _ qq31) (Tropic.Pack.spot (Nat.pow 27 12)) qq90
                                                                                                                have qq94 := Tropic.Lin.ofZero _ _ true qq16 _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 qq16 _
                                                                                                                  (Tropic.spot_intro qq7 qq20 11 qq16 27 rfl rfl) qq15 _ (Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl) qq9 _
                                                                                                                  (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) (@Tropic.Op.subRow qq7 qq9 qq15)))
                                                                                                                have qq96 := Tropic.Lin.ofGood _ _ _ qq16 _ _ _ (Tropic.spot_intro qq7 qq20 12 qq15 27 rfl rfl) (Classical.byContradiction qq35)
                                                                                                                have qq100 := fun (qq98 : Tropic.Good qq7 true true qq16) => @Iff.mp (qq15 < 1) _ (Tropic.Op.ltNot qq7 qq15 qq9) (Slot.ell_lt
                                                                                                                  (Quote.s c)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq7 qq9 qq15) qq98)
                                                                                                                have qq102 := fun (qq93 : ¬Tropic.Cmp qq7 qq39 qq16 qq9) => have qq95 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) qq93 :); have qq97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 1))) qq95 (Tropic.Pack.spot (Nat.pow 27 12)) qq96 :);
                                                                                                                  (Tropic.Lin.finish qq7 qq20 true qq16 true (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro qq7 qq20 11 qq16 27 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11))
                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.spot (Nat.pow 27 12))))
                                                                                                                     (Tropic.Lin.plus _ _ _ _ _ qq94 _ qq97) 0 (@Tropic.checked qq7 qq20 _ 27 rfl rfl) qq100 :)
                                                                                                                have qq106 := fun (qq103 : Tropic.Good qq7 false false qq16) => have qq104 := (@Iff.mpr _ (Tropic.Good qq7 true true qq16)
                                                                                                                  (Tropic.Op.leSub qq7 qq9 qq15) (Tropic.Step.of_zero _ _ true qq103) :);
                                                                                                                  (@Iff.mp (qq15 < 1) _ (Tropic.Op.ltNot qq7 qq15 qq9) (Slot.ell_lt (Quote.s c)) qq104 :)
                                                                                                                have qq107 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 11 qq16 27 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) (Classical.byContradiction qq102) qq106 (Tropic.Mag.twoMark qq7 qq17)
                                                                                                                have qq110 := fun (qq92 : Tropic.Cmp qq7 qq39 qq8 qq16) => have qq108 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 11 qq16 27 rfl rfl) qq92
                                                                                                                  (Tropic.Step.cmp_z _ _ _ _ qq85) (Tropic.Mag.twoMark qq7 qq17) :); have qq109 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl) qq40 qq44 _
                                                                                                                  (Tropic.Mag.plus _ _ _ _ qq107 _ qq108) (@Tropic.checked qq7 qq20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq109 :)
                                                                                                                have qq111 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq20 11 qq16 27 rfl rfl) qq110
                                                                                                                have qq115 := fun (qq83 : ¬Tropic.Cmp qq7 qq39 qq8 qq10) => have qq112 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 3 qq10 27 rfl rfl) qq83 :); have qq113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                                                  (Nat.pow 27 11)) qq111 (Tropic.Pack.spot (Nat.pow 27 3)) qq112 :);
                                                                                                                  (Tropic.Lin.finish qq7 qq20 false qq8 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 27 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.spot
                                                                                                                     (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 3))))
                                                                                                                     (Tropic.Lin.plus _ _ _ _ _ qq91 _ qq113) 0 (@Tropic.checked qq7 qq20 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq85) :)
                                                                                                                have qq116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 3 qq10 27 rfl rfl) (Classical.byContradiction qq115) (Tropic.Step.cmp_z _ _ _ _ qq85)
                                                                                                                  (Tropic.Mag.twoMark qq7 qq17)
                                                                                                                have qq120 := fun (qq117 : Tropic.Good qq7 false false qq10) => have qq118 := (@Iff.mpr _ (Tropic.Good qq7 true true qq10)
                                                                                                                  (Tropic.Op.leSub qq7 qq8 qq9) (Tropic.Step.of_zero _ _ true qq117) :);
                                                                                                                  (@Iff.mp (1 < qq8) _ (Tropic.Op.ltNot qq7 qq9 qq8) (And.left (Params.gaps_floorWide qq2)) qq118 :)
                                                                                                                have qq124 := Tropic.spot_intro qq7 qq20 13 (Tropic.Op.sub qq7 qq11 qq17) 27 rfl rfl
                                                                                                                have qq125 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq11 qq17)) (Tropic.Op.leSub qq7 qq11 qq17)
                                                                                                                  (@And.right _ _ (@And.right _ _ hc))
                                                                                                                have qq129 := fun (qq122 : ¬Tropic.Promo qq7 true qq11 qq17) => have qq123 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 14 qq17 27 rfl rfl) qq122 :); have qq126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 14))) qq123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))
                                                                                                                  (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq124 qq125) :); have qq127 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                  (@Tropic.Lin.ofZero qq7 qq20 _ qq11 _ (@Tropic.Lin.radd qq7 qq20 _ _ (@Tropic.spot_intro qq7 qq20 13 _ 27 rfl rfl) qq17 _
                                                                                                                  (Tropic.spot_intro qq7 qq20 14 qq17 27 rfl rfl) qq11 _ (Tropic.spot_intro qq7 qq20 15 qq11 27 rfl rfl)
                                                                                                                  (@Tropic.Op.subRow qq7 qq11 qq17))) _ qq126 :);
                                                                                                                  (Tropic.Lin.finish qq7 qq20 true qq11 true (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro qq7 qq20 15 qq11 27 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot
                                                                                                                     (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                     (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) qq127 0
                                                                                                                     (@Tropic.checked qq7 qq20 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq19 qq11) (Slot.t_pos (Quote.s c))) :)
                                                                                                                have qq130 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq129)
                                                                                                                have qq131 := Tropic.Mag.weak _ _ _ qq39 _ _ (Tropic.spot_intro qq7 qq20 15 qq11 27 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 14 qq17 27 rfl rfl) qq130 qq47 (Tropic.Mag.twoMark qq7 qq17)
                                                                                                                have qq134 := fun (qq38 : Tropic.Cmp qq7 qq39 qq10 (qq11 * Slot.ell (Quote.s c))) => have qq121 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 3 qq10 27 rfl rfl) _ _ qq23 qq38 qq120 (Tropic.Mag.twoMark qq7 qq17) :);
                                                                                                                  have qq132 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq82 _ qq116) _ (Tropic.Mag.plus _ _ _ _ qq121 _ qq131) :);
                                                                                                                  have qq133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl) qq40 qq44 _ (Tropic.Mag.plus _ _ _ _ qq81 _ qq132)
                                                                                                                  (@Tropic.checked qq7 qq20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ qq133 :)
                                                                                                                have qq135 := Tropic.Lin.ofSmall _ _ true _ true _ _ qq23 qq134
                                                                                                                have qq138 := Tropic.Lin.ofZero _ _ true qq13 _ (@Tropic.Lin.rzNeg qq7 qq20 _ (@Tropic.Lin.radd qq7 qq20 _ _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 22 _ 27 rfl rfl) qq19 _ (@Tropic.spot_intro qq7 qq20 23 qq19 27 rfl rfl) qq13 _
                                                                                                                  (Tropic.spot_intro qq7 qq20 8 qq13 27 rfl rfl) (@Tropic.Op.subRow qq7 qq13 qq19)))
                                                                                                                have qq139 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq19)
                                                                                                                have qq140 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq7 qq20 23 qq19 27 rfl rfl) qq139
                                                                                                                have qq141 := Tropic.Op.maxY qq7 (Slot.mu (Quote.s c) - Quote.y c) qq19
                                                                                                                have qq142 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (@Tropic.spot_intro qq7 qq20 22 _ 27 rfl rfl) qq141
                                                                                                                have qq143 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 23)) qq140 (Tropic.Pack.spot (Nat.pow 27 22)) qq142
                                                                                                                have qq145 := fun (qq137 : ¬Tropic.Good qq7 true false qq13) => Tropic.Lin.finish qq7 qq20 true qq13 false (Tropic.Pack.spot
                                                                                                                  (Nat.pow 27 8)) (Tropic.spot_intro qq7 qq20 8 qq13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 22))))
                                                                                                                  (Tropic.Lin.plus _ _ _ _ _ qq138 _ qq143) 0 (@Tropic.checked qq7 qq20 _ 27 rfl rfl) qq137
                                                                                                                have qq147 := fun (qq136 : Tropic.Promo qq7 false qq10 qq13) => Tropic.Step.promo_sign _ _ _ _ qq136
                                                                                                                  (Classical.byContradiction qq145)
                                                                                                                have qq148 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq20 8 qq13 27 rfl rfl) qq147
                                                                                                                have qq149 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) qq135 (Tropic.Pack.spot
                                                                                                                  (Nat.pow 27 8)) qq148
                                                                                                                have qq152 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq19)
                                                                                                                have qq153 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq7 qq20 23 qq19 27 rfl rfl) qq152
                                                                                                                have qq154 := Tropic.spot_intro qq7 qq20 22 (Tropic.Op.sub qq7 qq13 qq19) 27 rfl rfl
                                                                                                                have qq170 := Tropic.spot_intro qq7 qq20 9 (Tropic.Op.sub qq7 qq8 y) 27 rfl rfl
                                                                                                                have qq171 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq8 y)) (Tropic.Op.leSub qq7 qq8 y) (@And.right _ _ hy)
                                                                                                                have qq173 := Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq7 qq20 11 qq16 27 rfl rfl)
                                                                                                                  (Classical.byContradiction qq65)
                                                                                                                have qq178 := fun (qq176 : Tropic.Good qq7 true true qq10) => @Iff.mp (1 < qq8) _ (Tropic.Op.ltNot qq7 qq9 qq8) (And.left
                                                                                                                  (Params.gaps_floorWide qq2)) (@Iff.mpr _ _ (Tropic.Op.leSub qq7 qq8 qq9) qq176)
                                                                                                                have qq182 := Tropic.Mag.strong _ _ qq4 _ _ _ (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl) qq40 qq44
                                                                                                                have qq184 := @Iff.mp _ (¬Tropic.Cmp qq7 qq4 qq9 (y - Quote.y c)) (@Iff.refl _) yy
                                                                                                                have qq185 := Tropic.checked qq7 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 27 3))))))) 27 rfl rfl
                                                                                                                have qq187 := fun (qq1 : ¬AlmostLE qq4 (Slot.mu (Quote.s c)) (Quote.y c)) => have qq161 := (fun
                                                                                                                  (qq160 : ¬Tropic.Cmp qq7 qq4 qq9 qq13) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq160) :); have qq164 := (fun
                                                                                                                  (qq159 : Tropic.Good qq7 true true qq13) => have qq162 := (Tropic.Step.sign_zero _ _
                                                                                                                  (Classical.byContradiction qq145) qq159 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq161) qq44 qq162 :) :);
                                                                                                                  have qq166 := (fun (qq151 : ¬Tropic.Good qq7 false false qq14) => have qq155 := (Tropic.Op.maxComp qq7 (Slot.mu
                                                                                                                  (Quote.s c) - Quote.y c) qq19 qq151 :); have qq156 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq7 qq13 qq19) true qq155 :);
                                                                                                                  have qq157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))) qq153 (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 22))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq154 qq156) :);
                                                                                                                  have qq158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq20 _ qq13 _ (@Tropic.Lin.radd qq7 qq20 _ _
                                                                                                                  (@Tropic.spot_intro qq7 qq20 22 _ 27 rfl rfl) qq19 _ (Tropic.spot_intro qq7 qq20 23 qq19 27 rfl rfl) qq13 _
                                                                                                                  (Tropic.spot_intro qq7 qq20 8 qq13 27 rfl rfl) (@Tropic.Op.subRow qq7 qq13 qq19))) _ qq157 :);
                                                                                                                  (Tropic.Lin.finish qq7 qq20 true qq13 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro qq7 qq20 8 qq13 27 rfl rfl)
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 23)))
                                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23)))
                                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))))) qq158 0 (@Tropic.checked qq7 qq20 _ 27 rfl rfl) qq164 :) :);
                                                                                                                  have qq168 := (fun (qq150 : Tropic.Cmp qq7 qq39 qq10 qq14) => Tropic.Step.cmp_link _ _ _ _ qq150 qq120
                                                                                                                  (Classical.byContradiction qq166) :); have qq169 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                  (Tropic.spot_intro qq7 qq20 7 qq14 27 rfl rfl) qq168 :); have qq172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 7))) qq169 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))
                                                                                                                  (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ qq170 qq171) :); have qq180 := (fun (qq5 : ¬Tropic.Promo qq7 true qq10 (y - Quote.y c)) =>
                                                                                                                  have qq174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))
                                                                                                                  (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq29 qq5) (Tropic.Pack.spot (Nat.pow 27 11)) qq173 :);
                                                                                                                  have qq175 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq37 _ qq149) _
                                                                                                                  (Tropic.Lin.plus _ _ _ _ _ qq172 _ qq174) :); (Tropic.Lin.finish qq7 qq20 true qq10 true (Tropic.Pack.spot (Nat.pow 27 3))
                                                                                                                  (@Tropic.spot_intro qq7 _ 3 qq10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot
                                                                                                                  (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                                                                                                                  (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))))) (Tropic.Pack.spot
                                                                                                                  (Nat.pow 27 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.spot (Nat.pow 27 8))))
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot
                                                                                                                  (Nat.pow 27 11))))) qq175 0 (@Tropic.checked qq7 qq20 _ 27 rfl rfl) qq178 :) :); have qq181 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                                  (Classical.byContradiction qq180) :); have qq183 := (Tropic.Mag.plus _ _ _ _ qq182 _ (@Tropic.Mag.plus qq7 qq20 qq4 _
                                                                                                                  (@Tropic.Mag.weak qq7 qq20 qq4 qq39 qq8 _ (Tropic.spot_intro qq7 qq20 2 qq8 27 rfl rfl) qq10 _
                                                                                                                  (Tropic.spot_intro qq7 qq20 3 qq10 27 rfl rfl) (Classical.byContradiction qq115) (Tropic.Step.cmp_z _ _ _ _ qq85)
                                                                                                                  (@Tropic.Mag.twoMark qq7 qq4)) _ (@Tropic.Mag.weak qq7 qq20 qq4 qq39 qq10 _
                                                                                                                  (Tropic.spot_intro qq7 qq20 3 qq10 27 rfl rfl) _ _ qq29 qq181 qq120 (@Tropic.Mag.twoMark qq7 qq4))) :);
                                                                                                                  have qq186 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq29 _ _ (Tropic.spot_intro qq7 qq20 1 qq9 27 rfl rfl) qq184
                                                                                                                  (Tropic.Step.cmp_link _ qq39 _ _ qq181 qq120) _ qq183 qq185 :); (Tropic.Mag.finish _ _ qq186 :)
                                                                                                                exact Classical.byContradiction qq187))) B ?_
    intro k
    rw [z.MM_width hs hx.1 wx.1 hy.1 wy.1 xx yy]
    exact z.MM_peer p wx.1 wy.1 ((b c a k).cheap (net.1 j) wy)
  rw [qMM]
  have gap := sale j wx wy B (b c a)
  rw [u,div_one] at gap
  have same : y*s.nu + z.K0*s.self =ₐ[z.G.v] z.limit c :=
    (yy.mul p.nu (by (set_option backward.isDefEq.respectTransparency false in
                      let qq2 := z.toSettings
                      have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                      let qq5 := qq2.bar
                      let qq6 := Tropic.Step.one qq4
                      have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v qq2.u) qq5 qq6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq2)))
                      let qq8 := Scale.v qq2.r
                      have qq9 := Tropic.Step.cmp_link qq4 qq8 qq5 qq6 (@And.right _ _ (@Settings.on_r qq2)) (Tropic.Step.cmp_z _ _ _ _ qq7)
                      have qq10 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Scale.v (Params.d z.toParams)) qq8) (Scale.v qq2.h)) (Scale.v qq2.G))
                      have qq11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq10)
                      have qq12 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v qq2.h)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                        Tropic.Step.cost qq4 (Scale.v qq2.h)) fun h => Scale.v qq2.G) (Tropic.fork qq4 5 (fun h => Tropic.Step.cost qq4 (Scale.v qq2.G)) fun h => y)) }) 1 qq5 7 rfl rfl
                      have qq13 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v qq2.h)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                        Tropic.Step.cost qq4 (Scale.v qq2.h)) fun h => Scale.v qq2.G) (Tropic.fork qq4 5 (fun h => Tropic.Step.cost qq4 (Scale.v qq2.G)) fun h => y)) }) 0 qq6 7 rfl rfl
                      have qq14 := Tropic.Mag.weak _ _ _ _ _ _ qq12 _ _ qq13 (And.right (Settings.on_r qq2)) (Tropic.Step.cmp_z _ _ _ _ qq7) (Tropic.Mag.rightMark _ _ _ _ qq11)
                      have qq15 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) qq9 _ qq14
                        (@Tropic.checked qq4 _ _ 7 rfl rfl)
                      have qq16 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq2)))
                      have qq17 := @Iff.mp _ (¬Tropic.Cmp qq4 qq8 (Scale.v qq2.h) qq6) (@Iff.refl _) (And.left (And.right qq16))
                      have qq18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq13)) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl)
                        (@Tropic.Mag.rightMark qq4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq10))) _ (@Tropic.Mag.weak qq4 _ _ _ _ _ (@Tropic.spot_intro qq4 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 3 _ 7 rfl rfl)
                        (@Tropic.Step.cost_lb qq4 _) (@Tropic.Step.cmp_z qq4 qq8 _ qq6 qq17) (@Tropic.Mag.twoMark qq4 _)))
                      have qq19 := Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ (@Tropic.spot_intro qq4 _ 2 _ 7 rfl rfl) qq17 qq9 _ qq18 (@Tropic.checked qq4 _ _ 7 rfl rfl)
                      have qq20 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v qq2.h)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                        Tropic.Step.cost qq4 (Scale.v qq2.h)) fun h => Scale.v qq2.G) (Tropic.fork qq4 5 (fun h => Tropic.Step.cost qq4 (Scale.v qq2.G)) fun h => y)) }) 4 (Scale.v qq2.G) 7 rfl rfl
                      have qq21 := Tropic.spot_intro qq4 ({ base := 7, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => qq5) fun h => Scale.v qq2.h)) (Tropic.fork qq4 4 (Tropic.fork qq4 3 (fun h =>
                        Tropic.Step.cost qq4 (Scale.v qq2.h)) fun h => Scale.v qq2.G) (Tropic.fork qq4 5 (fun h => Tropic.Step.cost qq4 (Scale.v qq2.G)) fun h => y)) }) 5 (Tropic.Step.cost qq4 (Scale.v qq2.G)) 7 rfl rfl
                      have qq22 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v qq2.h) (Scale.v qq2.G) qq6) (@Iff.refl _) (@And.right _ _ (And.right qq16))
                      have qq23 := Tropic.Mag.twoMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Scale.v (Params.d z.toParams)) qq8) (Scale.v qq2.h)) (Scale.v qq2.G))
                      have qq24 := Tropic.Mag.weak _ _ _ (Tropic.Step.two qq4) _ _ qq20 _ _ qq21 (Tropic.Step.cost_lb qq4 (Scale.v qq2.G)) (Tropic.Step.cmp_z _ _ _ _ qq22) qq23
                      have qq25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark qq4 _ _ _ qq10)) _ qq24
                      have qq26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq13)) _ qq25
                      have qq27 := Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ (@Tropic.spot_intro qq4 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right qq16))) qq9 _ qq26 (@Tropic.checked qq4 _ _ 7 rfl rfl)
                      have qq28 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq15 qq19) qq27
                      have qq31 := fun (qq1 : ¬Grow (Scale.v qq2.G) y 1) => have qq29 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq13 _ _ (@Tropic.spot_intro qq4 _ 6 y 7 rfl rfl) qq1 qq9 _ (@Tropic.Mag.weak qq4 _ _ _ y _
                        (@Tropic.spot_intro qq4 _ 6 y 7 rfl rfl) qq6 _ qq13 (@And.right _ _ (@And.left _ _ hy)) (@Tropic.Step.cmp_z qq4 _ y qq6 qq1) (@Tropic.Mag.leftMark qq4 _ _ qq8 qq11)) (@Tropic.checked qq4 _ _ 7 rfl rfl) :);
                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq28 qq29) :)
                      exact Classical.byContradiction qq31)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                  let qq2 := z.toParams
                                                                  let qq3 := qq2.toSettings
                                                                  let qq4 := Scale.v qq3.G
                                                                  have qq5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq3)))
                                                                  have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                  let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                                                  let qq8 := Scale.v (Params.d qq2)
                                                                  let qq9 := Tropic.Step.one qq7
                                                                  have qq10 := @Iff.mp _ (¬Tropic.Cmp qq7 qq8 qq3.bar qq9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq2))
                                                                  let qq11 := Scale.v qq3.r
                                                                  have qq12 := Tropic.Step.cmp_link qq7 qq11 qq3.bar qq9 (And.left qq5) (Tropic.Step.cmp_z _ _ _ _ qq10)
                                                                  let qq14 := Tropic.Step.zero qq7
                                                                  have qq16 := fun (qq13 : Tropic.Good qq7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq7 true true (Slot.t s)) (Tropic.Op.ltNot qq7 qq14 (Slot.t s))
                                                                    (Slot.t_pos s) (Tropic.Step.of_zero qq7 (Slot.t s) true qq13)
                                                                  let qq18 := HB.ell (Slot.I s)
                                                                  have qq20 := fun (qq17 : Tropic.Good qq7 false false qq18) => @Iff.mp (0 < qq18) (¬Tropic.Good qq7 true true qq18) (Tropic.Op.ltNot qq7 qq14 qq18) (HB.ell_pos (Slot.I s))
                                                                    (Tropic.Step.of_zero qq7 qq18 true qq17)
                                                                  let qq21 := Slot.t s * Slot.ell s
                                                                  have qq22 := Tropic.Step.prod_nz qq7 (Slot.t s) qq18 qq21 rfl qq16 qq20
                                                                  let qq23 := (Slot.a s)⁻¹
                                                                  let qq24 := Slot.mu s / Slot.a s
                                                                  let qq25 := Params.slotCap qq2
                                                                  let qq26 := Tropic.Op.sub qq7 (Slot.nu s) qq24
                                                                  let qq27 := Params.floorWide qq2
                                                                  have qq28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  let qq29 := HB.b (Slot.I s)
                                                                  let qq30 := HB.a (Slot.I s)
                                                                  let qq31 : (Tropic.Basis qq7) := { base := 27, env := Tropic.fork qq7 16 (Tropic.fork qq7 7 (Tropic.fork qq7 3 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h =>
                                                                                                       Slot.nu s) (Tropic.fork qq7 2 (fun h => Slot.t s) fun h => qq18)) (Tropic.fork qq7 5 (Tropic.fork qq7 4 (fun h => qq21) fun h => qq23)
                                                                                                       (Tropic.fork qq7 6 (fun h => qq24) fun h => Tropic.Step.cost qq7 qq25))) (Tropic.fork qq7 11 (Tropic.fork qq7 9 (Tropic.fork qq7 8
                                                                                                       (fun h => qq25) fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) (Tropic.fork qq7 10 (fun h => qq26) fun h => qq27))
                                                                                                       (Tropic.fork qq7 13 (Tropic.fork qq7 12 (fun h => Tropic.Step.cost qq7 qq27) fun h => qq8) (Tropic.fork qq7 14 (fun h =>
                                                                                                       Tropic.Step.cost qq7 qq8) (Tropic.fork qq7 15 (fun h => qq3.bar) fun h => Scale.v qq3.h))))) (Tropic.fork qq7 25 (Tropic.fork qq7 20
                                                                    (Tropic.fork qq7 18 (Tropic.fork qq7 17 (fun h => Tropic.Step.cost qq7 (Scale.v qq3.h)) fun h => qq4) (Tropic.fork qq7 19 (fun h => Tropic.Step.cost qq7 qq4) fun h => 2))
                                                                    (Tropic.fork qq7 22 (Tropic.fork qq7 21 (fun h => Tropic.Op.sub qq7 qq9 qq18) fun h => Tropic.Op.sub qq7 (Scale.v ⊥) 2) (Tropic.fork qq7 23 (fun h => Scale.v ⊥)
                                                                    (Tropic.fork qq7 24 (fun h => Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) fun h => Tropic.Op.sub qq7 qq23 qq25)))) (Tropic.fork qq7 29
                                                                    (Tropic.fork qq7 27 (Tropic.fork qq7 26 (fun h => Tropic.Op.sub qq7 (Slot.t s) qq25) fun h => Tropic.Step.cost qq7 qq11) (Tropic.fork qq7 28 (fun h => qq11) fun h =>
                                                                    Tropic.Op.sub qq7 2 qq11)) (Tropic.fork qq7 31 (Tropic.fork qq7 30 (fun h => Tropic.Op.sub qq7 (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.mu s / Slot.b s)
                                                                    (Tropic.fork qq7 32 (fun h => Tropic.Op.sub qq7 qq29 qq30) (Tropic.fork qq7 33 (fun h => qq30) fun h => qq29))))) }
                                                                  have qq32 := Tropic.spot_intro qq7 qq31 2 (Slot.t s) 27 rfl rfl
                                                                  have qq33 := Tropic.Mag.ofMul _ _ _ _ qq32 _ _ (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 4 qq21 27 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                                    (fixed ℝ)) qq21) qq22
                                                                  let qq34 := Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 (Tropic.Mag.join qq7 qq4 qq25) qq27) qq8) qq11) (Scale.v qq3.h)
                                                                  have qq37 := fun (qq35 : Tropic.Good qq7 false false qq23) => @Iff.mp (0 < qq30) (¬Tropic.Good qq7 true true qq30) (Tropic.Op.ltNot qq7 qq14 qq30) (HB.a_pos (Slot.I s))
                                                                    (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 qq30 qq23 rfl _ _) (@Tropic.Step.of_zero qq7 qq23 _ qq35))
                                                                  have qq38 := Tropic.Step.prod_nz qq7 qq21 qq23 qq24 (Tropic.Op.divRow qq7 qq21 qq30) qq22 qq37
                                                                  have qq39 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq31 4 qq21 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 5 qq23 27 rfl rfl) _ _
                                                                    (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) (Tropic.Op.divRow qq7 qq21 qq30) qq38
                                                                  have qq40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq33) _ (Tropic.Mag.ofUnit _ _ qq34 _ qq39)
                                                                  have qq41 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq7 qq34 _ qq11 (@Tropic.Mag.leftMark qq7 qq34 _ _ (@Tropic.Mag.rootMark qq7 qq34)))
                                                                  have qq42 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq41)
                                                                  have qq43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 7 _ 27 rfl rfl) qq42
                                                                  let qq44 := Scale.v qq3.u
                                                                  have qq45 := @Iff.mp _ (¬Tropic.Cmp qq7 qq44 qq25 qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                                  let qq46 := Tropic.Step.two qq7
                                                                  have qq47 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 7 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq25)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq45) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq48 := Tropic.spot_intro qq7 qq31 9 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 27 rfl rfl
                                                                  have qq50 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq31 20 2 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (Tropic.Op.castRow qq7 2)
                                                                  have qq51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 21 _ 27 rfl rfl) qq18 _
                                                                    (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) qq9 _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) (@Tropic.Op.subRow qq7 qq9 qq18))) 2
                                                                  have qq52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 22 _ 27 rfl rfl) _ _
                                                                    (Tropic.spot_intro qq7 qq31 20 2 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 23 _ 27 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ (@Tropic.Lin.radd qq7 qq31 _ _
                                                                    (@Tropic.spot_intro qq7 qq31 24 _ 27 rfl rfl) _ _ qq48 _ _ (@Tropic.spot_intro qq7 qq31 23 _ 27 rfl rfl) (@Tropic.Op.subRow qq7 _ _))
                                                                  have qq53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq50 _ qq51) _ qq52
                                                                  have qq56 := fun (qq54 : ¬Tropic.Good qq7 true false (Tropic.Op.sub qq7 qq9 qq18)) => @Iff.mp (qq18 < 1) _ (Tropic.Op.ltNot qq7 qq18 qq9) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                    (@Tropic.Op.leSub qq7 qq9 qq18) (@Tropic.Step.sign_cover qq7 _ qq54))
                                                                  have qq57 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (@Tropic.spot_intro qq7 qq31 21 _ 27 rfl rfl) (Classical.byContradiction qq56)
                                                                  have qq58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 21)) qq57 2
                                                                  have qq59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq18 _ qq53) _ qq58
                                                                  have qq60 := Tropic.spot_intro qq7 qq31 22 (Tropic.Op.sub qq7 (Scale.v ⊥) 2) 27 rfl rfl
                                                                  have qq61 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) Scale.v_bot)
                                                                  have qq62 := Tropic.spot_intro qq7 qq31 24 (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 27 rfl rfl
                                                                  have qq63 := Tropic.Op.eqSub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                                  have qq64 := @Iff.mp _ (Tropic.Good qq7 false false (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) qq63 rfl
                                                                  have qq65 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq62 (Tropic.Step.of_zero _ _ true qq64)
                                                                  have qq69 := fun (qq49 : ¬Tropic.Promo qq7 true qq18 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have qq66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq48 qq49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) qq65 :);
                                                                    have qq67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq60 qq61) _ qq66 :);
                                                                    (Tropic.Lin.finish qq7 qq31 true qq18 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 27 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22))
                                                                       (Tropic.Pack.spot (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24))
                                                                       (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 23)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 21)) 2)) (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ qq59 _ qq67) 1 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq14 qq18) (HB.ell_pos (Slot.I s))) :)
                                                                  have qq70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq69)
                                                                  have qq71 := Tropic.Mag.weak _ _ _ qq46 _ _ qq48 _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                                    (Tropic.Step.cmp_link _ qq46 _ _ qq70 qq20) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq47 2) _ qq71
                                                                  have qq73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq43 2) _ qq72
                                                                  have qq74 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) _ _ qq48 qq70 qq20 (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq75 := Tropic.spot_intro qq7 qq31 1 (Slot.nu s) 27 rfl rfl
                                                                  have qq77 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 qq26 _ (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) qq24 _
                                                                    (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) _ _ qq75 (@Tropic.Op.subRow qq7 _ qq24)))
                                                                  have qq79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq31 qq34 _ (@Tropic.Mag.ofUnit qq7 qq31 qq34 _ (@Tropic.Mag.ofOne qq7 qq31 _
                                                                    (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ qq34 _ qq33)) _ (@Tropic.Mag.plus qq7 qq31 qq34 _ (Tropic.Mag.ofUnit _ _ qq34 _ qq39) _
                                                                    (@Tropic.Mag.plus qq7 qq31 qq34 _ (Tropic.Mag.times _ _ _ _ qq43 2) _ (Tropic.Mag.times _ _ _ _ qq47 2)))
                                                                  have qq80 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 27 _ 27 rfl rfl) (@Tropic.Mag.rightMark qq7 qq34 _ qq11 (@Tropic.Mag.leftMark qq7 qq34 _ _
                                                                    (@Tropic.Mag.rootMark qq7 qq34)))
                                                                  have qq82 := Tropic.Lin.rzPlus _ _ _ qq50 _ (@Tropic.Lin.rzPlus qq7 qq31 _ qq51 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 29 _ 27 rfl rfl) qq11 _
                                                                    (Tropic.spot_intro qq7 qq31 28 qq11 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 20 2 27 rfl rfl) (@Tropic.Op.subRow qq7 _ qq11)))
                                                                  have qq85 := Tropic.spot_intro qq7 qq31 29 (Tropic.Op.sub qq7 2 qq11) 27 rfl rfl
                                                                  have qq86 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 2 qq11)) (Tropic.Op.leSub qq7 2 qq11) (@Scale.two_le _)
                                                                  have qq87 := Tropic.Lin.plus _ _ _ _ _ qq58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Lin.ofGood _ _ _ qq18 _ _ _ qq85 qq86)
                                                                  have qq89 := fun (qq81 : ¬Tropic.Promo qq7 true qq18 qq11) => have qq83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 28 qq11 27 rfl rfl) qq81 :);
                                                                    have qq84 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq18 _ qq82) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))) qq83 :);
                                                                    (Tropic.Lin.finish qq7 qq31 true qq18 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 2)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 27 21)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))))) (Tropic.Lin.plus _ _ _ _ _ qq84 _ qq87) 1 (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                       (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq14 qq18) (HB.ell_pos (Slot.I s))) :)
                                                                  have qq90 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq89)
                                                                  have qq91 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 28 qq11 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 27 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq11)
                                                                    (Tropic.Step.cmp_link _ qq46 _ _ qq90 qq20) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq92 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 3 qq18 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 28 qq11 27 rfl rfl) qq90 qq20
                                                                    (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq93 := Tropic.Mag.plus _ _ _ _ qq80 _ (Tropic.Mag.plus _ _ _ _ qq91 _ qq92)
                                                                  have qq97 := Tropic.spot_intro qq7 qq31 25 (Tropic.Op.sub qq7 qq23 qq25) 27 rfl rfl
                                                                  have qq98 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq23 qq25)) (Tropic.Op.leSub qq7 qq23 qq25) (@And.left _ _ (@And.right _ _ hs))
                                                                  have qq103 := fun (qq101 : Tropic.Good qq7 true true qq23) => @Iff.mp (0 < qq30) (¬Tropic.Good qq7 true true qq30) (Tropic.Op.ltNot qq7 qq14 qq30) (HB.a_pos (Slot.I s))
                                                                    (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 qq30 qq23 rfl _ _) qq101)
                                                                  have qq105 := fun (qq95 : ¬Tropic.Promo qq7 true qq23 qq25) => have qq96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) qq95 :);
                                                                    have qq99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) qq96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25)))
                                                                    (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ qq97 qq98) :); have qq100 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq31 _ qq23 _ (@Tropic.Lin.radd qq7 qq31 _ _
                                                                    (@Tropic.spot_intro qq7 qq31 25 _ 27 rfl rfl) qq25 _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) qq23 _ (Tropic.spot_intro qq7 qq31 5 qq23 27 rfl rfl)
                                                                    (@Tropic.Op.subRow qq7 qq23 qq25))) _ qq99 :); (Tropic.Lin.finish qq7 qq31 true qq23 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro qq7 qq31 5 qq23 27 rfl rfl)
                                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot
                                                                                                                      (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                      (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))) qq100 0
                                                                                                                      (@Tropic.checked qq7 qq31 _ 27 rfl rfl) qq103 :)
                                                                  have qq106 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq105)
                                                                  have qq107 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 5 qq23 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) qq106 qq37
                                                                    (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq110 := Tropic.spot_intro qq7 qq31 26 (Tropic.Op.sub qq7 (Slot.t s) qq25) 27 rfl rfl
                                                                  have qq111 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 (Slot.t s) qq25)) (Tropic.Op.leSub qq7 (Slot.t s) qq25) (@And.right _ _ (@And.right _ _ hs))
                                                                  have qq112 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ qq110 qq111
                                                                  have qq116 := fun (qq108 : ¬Tropic.Cmp qq7 qq46 (Slot.t s) qq25) => have qq109 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                    (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) qq108 :); have qq113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) qq109 (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 27 26))) qq112 :); have qq114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq31 _ _ _ (@Tropic.Lin.radd qq7 qq31 _ _
                                                                    (@Tropic.spot_intro qq7 qq31 26 _ 27 rfl rfl) qq25 _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) _ _ qq32 (@Tropic.Op.subRow qq7 _ qq25))) _ qq113 :);
                                                                    (Tropic.Lin.finish qq7 qq31 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 2)) qq32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))))) qq114 0 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq14
                                                                    (Slot.t s)) (Slot.t_pos s)) :)
                                                                  have qq117 := Tropic.Mag.weak _ _ _ _ _ _ qq32 _ _ (Tropic.spot_intro qq7 qq31 8 qq25 27 rfl rfl) (Classical.byContradiction qq116) qq16 (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq121 := @Iff.mp _ (¬Tropic.Cmp qq7 qq25 qq27 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                                  have qq122 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl)
                                                                  have qq123 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark qq7 qq34 _ qq27 qq41)
                                                                  have qq124 := @Iff.mp _ (¬Tropic.Cmp qq7 qq44 qq27 qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
                                                                  have qq125 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 11 qq27 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 12 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq27)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq124) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq126 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq122) _ (Tropic.Mag.plus _ _ _ _ qq123 _ qq125)
                                                                  have qq127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 11 qq27 27 rfl rfl) qq121 qq12 _ qq126
                                                                    (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq128 := @Iff.mp _ (¬Tropic.Cmp qq7 qq27 qq8 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
                                                                  have qq129 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq7 qq34 _ qq11 (@Tropic.Mag.leftMark qq7 qq34 _ _ (@Tropic.Mag.rootMark qq7 qq34)))
                                                                  have qq130 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 14 _ 27 rfl rfl) qq129
                                                                  have qq131 := @Iff.mp _ (¬Tropic.Cmp qq7 qq44 qq8 qq9) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d qq2))
                                                                  have qq132 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 13 qq8 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 14 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq8)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq131) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq133 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq122) _ (Tropic.Mag.plus _ _ _ _ qq130 _ qq132)
                                                                  have qq134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 13 qq8 27 rfl rfl) qq128 qq12 _ qq133
                                                                    (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq136 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 15 _ 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) (And.left qq5)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq10) (@Tropic.Mag.rightMark qq7 qq34 _ qq11 (@Tropic.Mag.leftMark qq7 qq34 _ _ (@Tropic.Mag.rootMark qq7 qq34)))
                                                                  have qq137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 15 _ 27 rfl rfl) qq10 qq12 _ qq136
                                                                    (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq138 := @Iff.mp _ (¬Tropic.Cmp qq7 qq11 (Scale.v qq3.h) qq9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ qq5))
                                                                  have qq139 := Tropic.Mag.weak _ _ _ qq46 _ _ (@Tropic.spot_intro qq7 qq31 16 _ 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 17 _ 27 rfl rfl) (@Tropic.Step.cost_lb qq7 _)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq138) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq7 qq31 qq34 _ _ (@Tropic.spot_intro qq7 qq31 17 _ 27 rfl rfl) (@Tropic.Mag.rightMark qq7 qq34 _ _
                                                                    (@Tropic.Mag.rootMark qq7 qq34))) _ qq139
                                                                  have qq141 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq122) _ qq140
                                                                  have qq142 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 16 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                    (@And.left _ _ (@And.right _ _ qq5))) qq12 _ qq141 (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq144 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq41)
                                                                  have qq145 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq31 19 _ 27 rfl rfl) qq144
                                                                  have qq146 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq3.h) qq4 qq9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ qq5))
                                                                  have qq147 := Tropic.Mag.weak _ _ _ qq46 _ _ (Tropic.spot_intro qq7 qq31 18 qq4 27 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq31 19 _ 27 rfl rfl) (Tropic.Step.cost_lb qq7 qq4)
                                                                    (Tropic.Step.cmp_z _ _ _ _ qq146) (Tropic.Mag.twoMark qq7 qq34)
                                                                  have qq148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq34 _ qq122) _ (Tropic.Mag.plus _ _ _ _ qq145 _ qq147)
                                                                  have qq149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 18 qq4 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                    (@And.right _ _ (@And.right _ _ qq5))) qq12 _ qq148 (@Tropic.checked qq7 qq31 _ 27 rfl rfl)
                                                                  have qq159 := Tropic.Lin.ofZero _ _ true qq26 _ (@Tropic.Lin.rzPlus qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 30 _ 27 rfl rfl) _ _ qq75 _ _
                                                                    (@Tropic.spot_intro qq7 qq31 31 _ 27 rfl rfl) (@Tropic.Op.subRow qq7 _ _)) _ (@Tropic.Lin.radd qq7 qq31 qq26 _ (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) qq24 _
                                                                    (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) _ _ qq75 (@Tropic.Op.subRow qq7 _ qq24)))
                                                                  have qq160 := Tropic.spot_intro qq7 qq31 31 (Slot.mu s / Slot.b s) 27 rfl rfl
                                                                  have qq164 := fun (qq162 : ¬Tropic.Good qq7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq7 true true (Slot.t s)) (Tropic.Op.ltNot qq7 qq14 (Slot.t s))
                                                                    (Slot.t_pos s) (Tropic.Step.sign_cover _ _ qq162)
                                                                  have qq167 := fun (qq165 : ¬Tropic.Good qq7 true false qq18) => @Iff.mp (0 < qq18) (¬Tropic.Good qq7 true true qq18) (Tropic.Op.ltNot qq7 qq14 qq18) (HB.ell_pos (Slot.I s))
                                                                    (Tropic.Step.sign_cover _ _ qq165)
                                                                  have qq168 := Tropic.Step.prod_sign qq7 (Slot.t s) qq18 qq21 rfl false false (Classical.byContradiction qq164) (Classical.byContradiction qq167)
                                                                  let qq169 := Tropic.Op.inv qq7 qq29
                                                                  have qq170 := Tropic.Step.inv_good qq7 qq29 qq169 rfl true false
                                                                  have qq172 := Tropic.Lin.ofZero _ _ true qq29 _ (@Tropic.Lin.rzNeg qq7 qq31 _ (@Tropic.Lin.radd qq7 qq31 _ _ (@Tropic.spot_intro qq7 qq31 32 _ 27 rfl rfl) qq30 _
                                                                    (@Tropic.spot_intro qq7 qq31 33 qq30 27 rfl rfl) qq29 _ (Tropic.spot_intro qq7 qq31 34 qq29 27 rfl rfl) (@Tropic.Op.subRow qq7 qq29 qq30)))
                                                                  have qq173 := Tropic.Step.inv_good qq7 qq30 qq23 rfl true false
                                                                  have qq176 := fun (qq174 : ¬Tropic.Good qq7 true false qq23) => @Iff.mp (0 < qq30) (¬Tropic.Good qq7 true true qq30) (Tropic.Op.ltNot qq7 qq14 qq30) (HB.a_pos (Slot.I s))
                                                                    (@Iff.mp _ _ (@Tropic.Step.inv_good qq7 qq30 qq23 rfl _ _) (@Tropic.Step.sign_cover qq7 qq23 qq174))
                                                                  have qq177 := Tropic.Lin.ofGood _ _ _ qq29 _ _ _ (Tropic.spot_intro qq7 qq31 33 qq30 27 rfl rfl) (Iff.mp qq173 (Classical.byContradiction qq176))
                                                                  have qq180 := fun (qq178 : ¬Tropic.Good qq7 true false (Tropic.Op.sub qq7 qq29 qq30)) => Iff.mp (Tropic.Op.ltNot qq7 qq30 qq29) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                    (@Tropic.Op.leSub qq7 qq29 qq30) (@Tropic.Step.sign_cover qq7 _ qq178))
                                                                  have qq181 := Tropic.Lin.ofGood _ _ _ qq29 _ _ _ (@Tropic.spot_intro qq7 qq31 32 _ 27 rfl rfl) (Classical.byContradiction qq180)
                                                                  have qq182 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 33)) qq177 (Tropic.Pack.spot (Nat.pow 27 32)) qq181
                                                                  have qq184 := fun (qq171 : ¬Tropic.Good qq7 true false qq29) => Tropic.Lin.finish qq7 qq31 true qq29 false (Tropic.Pack.spot (Nat.pow 27 34))
                                                                    (Tropic.spot_intro qq7 qq31 34 qq29 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 32)) (Tropic.Pack.spot
                                                                    (Nat.pow 27 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 34))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 33)) (Tropic.Pack.spot (Nat.pow 27 32))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ qq172 _ qq182) 0 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) qq171
                                                                  have qq185 := Tropic.Step.prod_sign qq7 qq21 qq169 (Slot.mu s / Slot.b s) (Tropic.Op.divRow qq7 qq21 qq29) false false qq168 (Iff.mpr qq170 (Classical.byContradiction qq184))
                                                                  have qq186 := fun (qq161 : Tropic.Promo qq7 false qq26 (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ qq161 qq185
                                                                  have qq187 := Tropic.Lin.plus _ _ _ _ _ qq159 (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq160 qq186)
                                                                  have qq188 := Tropic.spot_intro qq7 qq31 30 (Tropic.Op.sub qq7 (Slot.mu s / Slot.b s) (Slot.nu s)) 27 rfl rfl
                                                                  have qq189 := Tropic.Op.leSub qq7 (Slot.mu s / Slot.b s) (Slot.nu s)
                                                                  have qq190 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 (Slot.mu s / Slot.b s) (Slot.nu s))) qq189 (And.left (Slot.nu_bounds s))
                                                                  have qq204 := Tropic.checked qq7 qq31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) 2) (Tropic.Pack.plus
                                                                    (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 27 10))))))))) 27 rfl rfl
                                                                  have qq209 := fun (qq1 : ¬Grow qq4 (Slot.nu s) 1) => have qq151 := (fun (qq78 : Tropic.Cmp qq7 qq46 (Slot.nu s) qq24) => have qq94 := (Tropic.Mag.weak _ _ _ _ _ _ qq75 _ _
                                                                    (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) qq78 (Tropic.Step.cmp_z qq7 qq4 (Slot.nu s) qq9 qq1) (Tropic.Mag.twoMark qq7 qq34) :);
                                                                    have qq118 := (Tropic.Mag.plus _ _ _ _ qq94 _ (Tropic.Mag.plus _ _ _ _ qq107 _ qq117) :); have qq119 := (Tropic.Mag.plus _ _ _ _ qq79 _
                                                                    (Tropic.Mag.plus _ _ _ _ qq93 _ qq118) :); have qq120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ qq75 qq1 qq12 _ qq119
                                                                    (@Tropic.checked qq7 qq31 _ 27 rfl rfl) :); have qq135 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq120 qq127) qq134 :);
                                                                    have qq143 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq135 qq137) qq142 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq143 qq149) :) :);
                                                                    have qq152 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) qq151 :); have qq156 := (fun (qq76 : ¬Tropic.Cmp qq7 qq46
                                                                    (Slot.nu s) qq26) => have qq153 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) qq76 :); have qq154 := (Tropic.Lin.plus _ _ _ _
                                                                    (Tropic.Pack.spot (Nat.pow 27 6)) qq152 (Tropic.Pack.spot (Nat.pow 27 10)) qq153 :); (Tropic.Lin.finish qq7 qq31 false (Slot.nu s) false (Tropic.Pack.spot
                                                                    (Nat.pow 27 1)) qq75 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 10))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ qq77 _ qq154) 0 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) (Tropic.Step.cmp_z qq7 qq4 (Slot.nu s) qq9 qq1) :) :);
                                                                    have qq157 := (Tropic.Mag.weak _ _ _ _ _ _ qq75 _ _ (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) (Classical.byContradiction qq156) (Tropic.Step.cmp_z qq7 qq4
                                                                    (Slot.nu s) qq9 qq1) (Tropic.Mag.twoMark qq7 qq34) :); have qq196 := (fun (qq193 : Tropic.Good qq7 true false qq26) => have qq194 := (Tropic.Step.sign_zero _ _ qq193
                                                                    (@Iff.mp _ _ (@Tropic.Op.leSub qq7 _ qq24) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq156)
                                                                    (Tropic.Step.cmp_z qq7 qq4 (Slot.nu s) qq9 qq1) qq194 :) :); have qq198 := (fun (qq158 : ¬Tropic.Cmp qq7 qq46 qq26 qq24) =>
                                                                    have qq191 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) qq158 :); have qq192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 27 30))) (Tropic.Lin.ofGood _ _ _ qq26 _ _ _ qq188 qq190) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) qq191 :);
                                                                    (Tropic.Lin.finish qq7 qq31 true qq26 false (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 30)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 27 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 27 1))))) (Tropic.Pack.spot (Nat.pow 27 31))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ qq187 _ qq192) 0 (@Tropic.checked qq7 qq31 _ 27 rfl rfl) qq196 :) :); have qq199 := (Tropic.Step.cmp_link _ _ _ _
                                                                    (Classical.byContradiction qq156) (Tropic.Step.cmp_z qq7 qq4 (Slot.nu s) qq9 qq1) :); have qq200 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                    (Tropic.spot_intro qq7 qq31 10 qq26 27 rfl rfl) _ _ (Tropic.spot_intro qq7 qq31 6 qq24 27 rfl rfl) (Classical.byContradiction qq198) qq199 (Tropic.Mag.twoMark qq7 qq34) :);
                                                                    have qq201 := (Tropic.Mag.plus _ _ _ _ qq107 _ (Tropic.Mag.plus _ _ _ _ qq117 _ qq200) :); have qq202 := (Tropic.Mag.plus _ _ _ _
                                                                    (Tropic.Mag.plus _ _ _ _ qq74 _ qq157) _ qq201 :); have qq203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq40 _ qq73) _ qq202 :);
                                                                    have qq205 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq31 0 qq9 27 rfl rfl) _ _ qq75 qq1 qq12 _ qq203 qq204 :); have qq206 := (Tropic.Mag.joinOut _ _ _ _
                                                                    (Tropic.Mag.joinOut _ _ _ _ qq205 qq127) qq134 :); have qq207 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq206 qq137) qq142 :);
                                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq207 qq149) :)
                                                                  exact Classical.byContradiction qq209))).add (p.self.mul_left (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                                     let qq2 := z.toSettings
                                                                                                                                     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                                     let qq4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                                                                                                                     let qq5 := qq2.bar
                                                                                                                                     let qq6 := Tropic.Step.one qq4
                                                                                                                                     have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v qq2.u) qq5 qq6) (@Iff.refl _) (@And.left _ _
                                                                                                                                       (@And.right _ _ (@Settings.gaps qq2)))
                                                                                                                                     have qq8 := Tropic.Step.cmp_link qq4 (Scale.v qq2.r) qq5 qq6 (@And.right _ _ (@Settings.on_r qq2))
                                                                                                                                       (Tropic.Step.cmp_z _ _ _ _ qq7)
                                                                                                                                     have qq9 := Tropic.spot_intro qq4
                                                                                                                                       ({ base := 5, env := Tropic.fork qq4 0 (fun h => qq6) fun h => z.K0 }) 0 qq6 5 rfl rfl
                                                                                                                                     have qq10 := Tropic.spot_intro qq4
                                                                                                                                       ({ base := 5, env := Tropic.fork qq4 0 (fun h => qq6) fun h => z.K0 }) 1 z.K0 5 rfl rfl
                                                                                                                                     have qq13 := Tropic.checked qq4 ({ base := 5, env := Tropic.fork qq4 0 (fun h => qq6) fun h => z.K0 })
                                                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                       (Nat.pow 5 1))))) 5 rfl rfl
                                                                                                                                     have qq15 := fun (qq1 : ¬Grow (Scale.v qq2.G) z.K0 1) => have qq11 := (Tropic.Step.cmp_z qq4
                                                                                                                                       (Scale.v qq2.G) z.K0 qq6 qq1 :); have qq12 := (Tropic.Mag.weak _ _ _
                                                                                                                                       (Tropic.Step.two qq4) _ _ qq10 _ _ qq9 (And.right (Ambient.bound_K0 z.toAmbient)) qq11
                                                                                                                                       (Tropic.Mag.twoMark qq4 (Scale.v qq2.G)) :);
                                                                                                                                       have qq14 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq9 _ _ qq10 qq1 qq8 _ qq12 qq13 :);
                                                                                                                                       (Tropic.Mag.finish _ _ qq14 :)
                                                                                                                                     exact Classical.byContradiction qq15)))
  change (z.height (z.MMN c.s c.x c.y B)).val ≤ₐ[Slack 600000000] z.limit c at gap
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := z.toParams
   let qq3 := qq2.toSettings
   let qq4 := qq3.G
   let qq5 := Chassis.height z.toChassis (MMN z (Quote.s c) (Quote.x c) (Quote.y c) B)
   let qq6 := y * Slot.nu s
   let qq7 := qq2.K0
   let qq8 := qq7 * Slot.self s
   let qq9 := qq6 + qq8
   let qq10 := Scale.res qq4 qq9
   have qq12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq12 }
   let qq14 := Scale.R.val qq10
   let qq15 := qq9 - qq14
   let qq16 := Params.limit qq2 c
   let qq17 := qq9 - qq16
   let qq18 := Tropic.Step.one qq13
   let qq19 := Scale.R.val qq5
   let qq20 := Tropic.Op.sub qq13 qq19 qq14
   let qq21 := qq19 - qq16
   let qq22 := max qq21 0
   let qq23 := Tropic.Op.sub qq13 qq22 qq21
   let qq24 := Scale.v qq4
   let qq25 := Slot.t s * Slot.nu s
   have qq26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq27 := HB.ell (Slot.I s)
   let qq28 := Slot.t s * 2
   let qq29 := qq28 / Slot.a s
   let qq30 := Slot.t s * qq29
   let qq31 := Params.slotCap qq2
   let qq32 := (Slot.a s)⁻¹
   let qq33 := qq3.bar
   let qq34 := Scale.v qq3.h
   let qq35 := Params.floorWide qq2
   let qq36 := Scale.v (Params.d qq2)
   let qq37 := Tropic.Step.zero qq13
   let qq38 : (Tropic.Basis qq13) := { base := 37, env := Tropic.fork qq13 23 (Tropic.fork qq13 11 (Tropic.fork qq13 5 (Tropic.fork qq13 2 (Tropic.fork qq13 0 (fun h => qq17) (Tropic.fork qq13 1 (fun h => qq18) fun h => qq9))
                                         (Tropic.fork qq13 3 (fun h => qq15) (Tropic.fork qq13 4 (fun h => qq20) fun h => qq14))) (Tropic.fork qq13 8 (Tropic.fork qq13 6 (fun h => qq19) (Tropic.fork qq13 7 (fun h => qq21) fun h => qq16))
                                         (Tropic.fork qq13 9 (fun h => qq23) (Tropic.fork qq13 10 (fun h => qq22) fun h => Tropic.Step.cost qq13 qq24)))) (Tropic.fork qq13 17 (Tropic.fork qq13 14 (Tropic.fork qq13 12 (fun h => qq24)
                                         (Tropic.fork qq13 13 (fun h => Scale.v (SlackS 600000000)) fun h => Tropic.Op.sub qq13 qq24 (Scale.v (SlackS 600000000)))) (Tropic.fork qq13 15 (fun h => qq25 / 2) (Tropic.fork qq13 16 (fun h =>
                                         qq25) fun h => Tropic.Op.sub qq13 (qq25 / 2) (Slot.self s)))) (Tropic.fork qq13 20 (Tropic.fork qq13 18 (fun h => Slot.self s) (Tropic.fork qq13 19 (fun h => Tropic.Op.sub qq13 qq18 qq7) fun h =>
                                         qq7)) (Tropic.fork qq13 21 (fun h => Tropic.Op.sub qq13 qq18 qq27) (Tropic.fork qq13 22 (fun h => qq27) fun h => Tropic.Op.sub qq13 (Slot.self s) qq30))))) (Tropic.fork qq13 35 (Tropic.fork qq13 29
     (Tropic.fork qq13 26 (Tropic.fork qq13 24 (fun h => qq30) (Tropic.fork qq13 25 (fun h => Tropic.Op.sub qq13 (Slot.t s) qq31) fun h => qq31)) (Tropic.fork qq13 27 (fun h => Slot.t s) (Tropic.fork qq13 28 (fun h => qq28) fun h => y)))
     (Tropic.fork qq13 32 (Tropic.fork qq13 30 (fun h => Slot.nu s) (Tropic.fork qq13 31 (fun h => qq6) fun h => qq32)) (Tropic.fork qq13 33 (fun h => qq29) (Tropic.fork qq13 34 (fun h => Tropic.Step.cost qq13 qq31) fun h => qq33))))
     (Tropic.fork qq13 41 (Tropic.fork qq13 38 (Tropic.fork qq13 36 (fun h => qq34) (Tropic.fork qq13 37 (fun h => Tropic.Step.cost qq13 qq34) fun h => qq35)) (Tropic.fork qq13 39 (fun h => Tropic.Step.cost qq13 qq35) (Tropic.fork qq13 40
     (fun h => qq36) fun h => Tropic.Step.cost qq13 qq36))) (Tropic.fork qq13 44 (Tropic.fork qq13 42 (fun h => Tropic.Op.sub qq13 qq35 y) (Tropic.fork qq13 43 (fun h => Tropic.Op.sub qq13 qq35 qq18) fun h => Tropic.Op.sub qq13 qq32 qq31))
     (Tropic.fork qq13 45 (fun h => qq8) (Tropic.fork qq13 46 (fun h => Tropic.Op.sub qq13 qq22 qq37) fun h => qq37))))) }
   have qq39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Tropic.Op.subRow qq13 qq19 qq14)
   have qq40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 7 qq21 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 8 qq16 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Tropic.Op.subRow qq13 qq19 qq16)
   have qq41 := Tropic.Lin.rzPlus _ _ _ qq39 _ (Tropic.Lin.rzNeg _ _ _ qq40)
   have qq42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 7 qq21 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) (Tropic.Op.subRow qq13 qq22 qq21)
   have qq43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 8 qq16 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (Tropic.Op.subRow qq13 qq9 qq16)
   have qq44 := Tropic.Lin.rzPlus _ _ _ qq43 _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq15 _ (@Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq14 _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (@Tropic.Op.subRow qq13 qq9 qq14)))
   have qq45 := Tropic.Lin.rzPlus _ _ _ qq41 _ (Tropic.Lin.rzPlus _ _ _ qq42 _ qq44)
   let qq47 := Tropic.Step.two qq13
   have qq51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq42) _ (@Tropic.Lin.rzPlus qq13 qq38 _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq43) _ (@Tropic.Lin.radd qq13 qq38 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq14 _
     (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (@Tropic.Op.subRow qq13 qq9 qq14)))
   have qq52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq13 qq38 _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq39) _ qq40) _ qq51
   let qq66 := Scale.v qq3.u
   have qq67 := @Iff.mp _ (¬Tropic.Cmp qq13 qq66 qq33 qq18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps qq3)))
   let qq68 := Scale.v qq3.r
   have qq69 := Tropic.Step.cmp_link qq13 qq68 qq33 qq18 (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq67)
   have qq70 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
   have qq71 := Tropic.Mag.ofUnit _ _ (Slack 600000000) _ (Tropic.Mag.negUnit _ _ _ qq70)
   have qq73 := Tropic.Mag.ofUnit _ _ qq47 _ (Tropic.Mag.negUnit _ _ _ qq70)
   have qq74 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps qq3)))
   have qq75 := @Iff.mp _ (¬Tropic.Cmp qq13 qq34 qq24 qq18) (@Iff.refl _) (And.right (And.right qq74))
   have qq76 := Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.cost_lb qq13 qq24) (Tropic.Step.cmp_z _ _ _ _ qq75)
   have qq82 := @Iff.mp _ (¬Tropic.Cmp qq13 qq47 qq24 qq18) (@Iff.refl _) (@And.left _ _ (@Settings.on_G qq3))
   have qq83 := Tropic.checked qq13 qq38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))))) 37 rfl rfl
   have qq85 := fun (qq72 : Tropic.Cmp qq13 qq47 (Tropic.Step.cost qq13 qq24) qq18) => have qq77 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq72 qq76
     (Tropic.Mag.rootMark qq13 qq47) :); have qq78 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq73 _ qq77) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     have qq79 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) qq78 :); have qq80 := (Tropic.Mag.plus _ _ _ _ qq79 _ (@Tropic.Mag.weak qq13 qq38 qq47 qq47 qq24 _
     (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq24) (Tropic.Step.cmp_z _ _ _ _ qq75) (Tropic.Mag.rootMark qq13 qq47)) :);
     have qq81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq47 _ qq70) _ qq80 :); have qq84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) qq82 qq69 _ qq81 qq83 :); (Tropic.Mag.finish _ _ qq84 :)
   have qq86 := Tropic.Mag.weak _ _ _ qq47 _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) (Tropic.Step.cost_ub _ _ qq85) qq76 (Tropic.Mag.twoMark qq13 (Slack 600000000))
   have qq87 := Tropic.spot_intro qq13 qq38 13 (Scale.v (SlackS 600000000)) 37 rfl rfl
   have qq90 := Tropic.spot_intro qq13 qq38 14 (Tropic.Op.sub qq13 qq24 (Scale.v (SlackS 600000000))) 37 rfl rfl
   have qq91 := Tropic.Op.eqSub qq13 qq24 (Scale.v (SlackS 600000000))
   have qq92 := @Iff.mp _ (Tropic.Good qq13 false false (Tropic.Op.sub qq13 qq24 (Scale.v (SlackS 600000000)))) qq91 (@congrArg _ (NSA.Obj.El (fixed ℝ)) _ _ Scale.v G)
   have qq93 := Tropic.Lin.ofGood _ _ false qq24 true _ _ qq90 qq92
   have qq97 := fun (qq88 : ¬Tropic.Cmp qq13 qq47 qq24 (Scale.v (SlackS 600000000))) => have qq89 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq87 qq88 :); have qq94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 13))) qq89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) qq93 :); have qq95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ qq24 _ (@Tropic.Lin.radd qq13 qq38 _ _
     (@Tropic.spot_intro qq13 qq38 14 _ 37 rfl rfl) _ _ qq87 qq24 _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) (@Tropic.Op.subRow qq13 qq24 _))) _ qq94 :);
     (Tropic.Lin.finish qq13 qq38 false qq24 true (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot
        (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))))) qq95 0
        (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq75) :)
   have qq98 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq97) (Tropic.Step.cmp_z _ _ _ _ qq75)
   have qq99 := Tropic.Mag.weak _ _ _ _ _ _ qq87 _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) qq98 (Tropic.Mag.rootMark qq13 (Slack 600000000))
   have qq100 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) _ _ qq87 (Classical.byContradiction qq97) (Tropic.Step.cmp_z _ _ _ _ qq75) (Tropic.Mag.twoMark qq13 (Slack 600000000))
   have qq101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq71 _ qq86) _ (Tropic.Mag.plus _ _ _ _ qq99 _ qq100)
   have qq102 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl) _ qq101 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq109 := Tropic.Lin.ofGood _ _ true qq20 false _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) (Tropic.Op.maxX qq13 qq21 qq37)
   have qq136 := Tropic.Lin.rzPlus _ _ _ qq39 _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq14 _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (@Tropic.Op.subRow qq13 qq9 qq14)))
   have qq165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 46 _ 37 rfl rfl) qq37 _ (@Tropic.spot_intro qq13 qq38 47 qq37 37 rfl rfl) qq22 _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl)
     (@Tropic.Op.subRow qq13 qq22 qq37)) _ (@Tropic.Lin.rzPlus qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 qq6 _ (@Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) qq8 _ (@Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq43))
   have qq166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq13 qq38 _ qq40 _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq42)) _ qq165
   have qq167 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) qq37)
   have qq168 := Tropic.Lin.ofGood _ _ _ qq23 _ _ _ (Tropic.spot_intro qq13 qq38 47 qq37 37 rfl rfl) qq167
   have qq175 := Tropic.spot_intro qq13 qq38 46 (Tropic.Op.sub qq13 qq22 qq37) 37 rfl rfl
   have qq179 := Tropic.spot_intro qq13 qq38 30 (Slot.nu s) 37 rfl rfl
   let qq182 := Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 qq24 qq36) qq68) qq34) qq31) qq35
   have qq184 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 43 _ 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq35 _
     (@Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) (@Tropic.Op.subRow qq13 qq35 qq18))) _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 21 _ 37 rfl rfl) qq27 _
     (Tropic.spot_intro qq13 qq38 22 qq27 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Tropic.Op.subRow qq13 qq18 qq27)))
   have qq185 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 42 _ 37 rfl rfl) y _ (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) qq35 _ (@Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl)
     (@Tropic.Op.subRow qq13 qq35 y)) _ qq184
   have qq190 := fun (qq188 : ¬Tropic.Good qq13 true false (Tropic.Op.sub qq13 qq35 qq18)) => @Iff.mp (1 < qq35) _ (Tropic.Op.ltNot qq13 qq18 qq35) (@And.left _ _ (@Params.gaps_floorWide qq2)) (@Iff.mpr _ _ (@Tropic.Op.leSub qq13 qq35 qq18)
     (@Tropic.Step.sign_cover qq13 _ qq188))
   have qq191 := Tropic.Lin.ofGood _ _ _ qq27 _ _ _ (@Tropic.spot_intro qq13 qq38 43 _ 37 rfl rfl) (Classical.byContradiction qq190)
   have qq194 := fun (qq192 : ¬Tropic.Good qq13 true false (Tropic.Op.sub qq13 qq18 qq27)) => @Iff.mp (qq27 < 1) _ (Tropic.Op.ltNot qq13 qq27 qq18) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub qq13 qq18 qq27)
     (@Tropic.Step.sign_cover qq13 _ qq192))
   have qq195 := Tropic.Lin.ofGood _ _ _ qq27 _ _ _ (@Tropic.spot_intro qq13 qq38 21 _ 37 rfl rfl) (Classical.byContradiction qq194)
   have qq196 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 43)) qq191 (Tropic.Pack.spot (Nat.pow 37 21)) qq195
   have qq197 := Tropic.spot_intro qq13 qq38 42 (Tropic.Op.sub qq13 qq35 y) 37 rfl rfl
   have qq198 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 qq35 y)) (Tropic.Op.leSub qq13 qq35 y) (@And.right _ _ hy)
   have qq199 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 42))) (Tropic.Lin.ofGood _ _ _ qq27 _ _ _ qq197 qq198) _ qq196
   have qq201 := fun (qq183 : ¬Tropic.Cmp qq13 qq47 qq27 y) => have qq186 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) qq183 :); have qq187 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq27 _ qq185) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 29))) qq186 :);
     (Tropic.Lin.finish qq13 qq38 true qq27 true (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.spot_intro qq13 qq38 22 qq27 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 37 42)) (Tropic.Pack.spot (Nat.pow 37 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 38)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 43)) (Tropic.Pack.spot
        (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 38))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 22))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 42))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 43))
        (Tropic.Pack.spot (Nat.pow 37 21))))) (Tropic.Lin.plus _ _ _ _ _ qq187 _ qq199) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot qq13 qq37 qq27) (@HB.ell_pos _)) :)
   have qq204 := fun (qq202 : Tropic.Good qq13 false false qq27) => @Iff.mp (0 < qq27) (¬Tropic.Good qq13 true true qq27) (Tropic.Op.ltNot qq13 qq37 qq27) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero qq13 qq27 true qq202)
   have qq205 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq201) qq204
   have qq206 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq13 qq182 _ qq31 (@Tropic.Mag.leftMark qq13 qq182 _ qq35 (@Tropic.Mag.rootMark qq13 qq182)))
   have qq207 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq206)
   have qq208 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.right _ _ (@And.left _ _ hy)) qq205 qq207
   have qq209 := Tropic.spot_intro qq13 qq38 27 (Slot.t s) 37 rfl rfl
   have qq212 := fun (qq210 : Tropic.Good qq13 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq13 true true (Slot.t s)) (Tropic.Op.ltNot qq13 qq37 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero qq13 (Slot.t s) true qq210)
   let qq221 := HB.a (Slot.I s)
   have qq224 := Tropic.spot_intro qq13 qq38 18 (Slot.self s) 37 rfl rfl
   have qq226 := Tropic.spot_intro qq13 qq38 23 (Tropic.Op.sub qq13 (Slot.self s) qq30) 37 rfl rfl
   have qq227 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 (Slot.self s) qq30)) (Tropic.Op.leSub qq13 (Slot.self s) qq30) (@And.right _ _ (@Slot.self_bounds s))
   have qq228 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ qq226 qq227
   have qq233 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 19 _ 37 rfl rfl) qq7 _ (@Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
     (@Tropic.Op.subRow qq13 qq18 qq7)) _ (@Tropic.Lin.rzNeg qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 21 _ 37 rfl rfl) qq27 _ (Tropic.spot_intro qq13 qq38 22 qq27 37 rfl rfl) qq18 _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Tropic.Op.subRow qq13 qq18 qq27)))
   have qq236 := Tropic.spot_intro qq13 qq38 19 (Tropic.Op.sub qq13 qq18 qq7) 37 rfl rfl
   have qq237 := @Iff.mp (1 ≤ qq7) (Tropic.Good qq13 true true (Tropic.Op.sub qq13 qq18 qq7)) (Tropic.Op.leSub qq13 qq18 qq7) (@And.left _ _ (@Ambient.bound_K0 _))
   have qq238 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Lin.ofGood _ _ _ qq27 _ _ _ qq236 qq237) (Tropic.Pack.spot (Nat.pow 37 21)) qq195
   have qq240 := fun (qq232 : ¬Tropic.Promo qq13 true qq27 qq7) => have qq234 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) qq232 :); have qq235 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq27 _ qq233) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20))) qq234 :);
     (Tropic.Lin.finish qq13 qq38 true qq27 true (Tropic.Pack.spot (Nat.pow 37 22)) (Tropic.spot_intro qq13 qq38 22 qq27 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 21)) (Tropic.Pack.spot (Nat.pow 37 22)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) (Tropic.Pack.spot (Nat.pow 37 21))))
        (Tropic.Lin.plus _ _ _ _ _ qq235 _ qq238) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq13 qq37 qq27) (HB.ell_pos (Slot.I s))) :)
   have qq241 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq240)
   have qq243 := Tropic.spot_intro qq13 qq38 15 (qq25 / 2) 37 rfl rfl
   have qq244 := Tropic.Op.flipMul qq13 qq25 (Tropic.Op.inv qq13 2) (qq25 / 2) (Tropic.Op.divRow qq13 qq25 2)
   have qq245 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow qq13 2)
   have qq246 := Tropic.Lin.rscale _ _ _ _ qq243 _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ qq244 qq245)
   have qq247 := Tropic.Lin.rzPlus _ _ _ qq246 _ (@Tropic.Lin.rzTimes qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 17 _ 37 rfl rfl) _ _ qq224 _ _ qq243 (@Tropic.Op.subRow qq13 _ _)) 2)
   have qq250 := Tropic.spot_intro qq13 qq38 17 (Tropic.Op.sub qq13 (qq25 / 2) (Slot.self s)) 37 rfl rfl
   have qq251 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 (qq25 / 2) (Slot.self s))) (Tropic.Op.leSub qq13 (qq25 / 2) (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
   have qq252 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Lin.ofGood _ _ _ qq25 _ _ _ qq250 qq251) 2
   have qq257 := fun (qq255 : ¬Tropic.Good qq13 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good qq13 true true (Slot.t s)) (Tropic.Op.ltNot qq13 qq37 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ qq255)
   have qq269 := fun (qq267 : ¬Tropic.Good qq13 true false qq7) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq240) (Tropic.Step.sign_cover _ _ qq267)
   have qq272 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ qq250 qq251
   have qq273 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) qq272 2
   have qq290 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 34 _ 37 rfl rfl) (@Tropic.Mag.rightMark qq13 qq182 _ qq31 (@Tropic.Mag.leftMark qq13 qq182 _ qq35 (@Tropic.Mag.rootMark qq13 qq182)))
   have qq291 := @Iff.mp _ (¬Tropic.Cmp qq13 qq66 qq31 qq18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
   have qq292 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 34 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq31) (Tropic.Step.cmp_z _ _ _ _ qq291)
     (Tropic.Mag.twoMark qq13 qq182)
   have qq293 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq290 2) _ (Tropic.Mag.times _ _ _ _ qq292 2)
   have qq299 := Tropic.spot_intro qq13 qq38 44 (Tropic.Op.sub qq13 qq32 qq31) 37 rfl rfl
   have qq300 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 qq32 qq31)) (Tropic.Op.leSub qq13 qq32 qq31) (@And.left _ _ (@And.right _ _ hs))
   have qq305 := fun (qq303 : Tropic.Good qq13 true true qq32) => @Iff.mp (0 < qq221) (¬Tropic.Good qq13 true true qq221) (Tropic.Op.ltNot qq13 qq37 qq221) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
     (@Tropic.Step.inv_good qq13 qq221 qq32 rfl _ _) qq303)
   have qq307 := fun (qq297 : ¬Tropic.Promo qq13 true qq32 qq31) => have qq298 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq297 :); have qq301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 26))) qq298 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 44))) (Tropic.Lin.ofGood _ _ _ qq32 _ _ _ qq299 qq300) :); have qq302 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ qq32 _
     (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 44 _ 37 rfl rfl) qq31 _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq32 _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl)
     (@Tropic.Op.subRow qq13 qq32 qq31))) _ qq301 :); (Tropic.Lin.finish qq13 qq38 true qq32 true (Tropic.Pack.spot (Nat.pow 37 32)) (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 37 44)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 44))))) qq302 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq305 :)
   have qq308 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq307)
   have qq311 := fun (qq309 : Tropic.Good qq13 false false qq32) => @Iff.mp (0 < qq221) (¬Tropic.Good qq13 true true qq221) (Tropic.Op.ltNot qq13 qq37 qq221) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good qq13 qq221 qq32 rfl _ _)
     (@Tropic.Step.of_zero qq13 qq32 _ qq309))
   have qq312 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq308 qq311 (Tropic.Mag.twoMark qq13 qq182)
   have qq315 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul qq13 (Slot.t s) 2 qq28 rfl) (Tropic.Op.castRow qq13 2)
   have qq316 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ qq209 _ _ qq315
   have qq317 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq13 qq38 _ (@Tropic.Lin.radd qq13 qq38 _ _ (@Tropic.spot_intro qq13 qq38 25 _ 37 rfl rfl) qq31 _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) _ _ qq209
     (@Tropic.Op.subRow qq13 _ qq31)) 2) _ (Tropic.Lin.rzNeg _ _ _ qq316)
   have qq320 := Tropic.spot_intro qq13 qq38 25 (Tropic.Op.sub qq13 (Slot.t s) qq31) 37 rfl rfl
   have qq321 := @Iff.mp _ (Tropic.Good qq13 true true (Tropic.Op.sub qq13 (Slot.t s) qq31)) (Tropic.Op.leSub qq13 (Slot.t s) qq31) (@And.right _ _ (@And.right _ _ hs))
   have qq322 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) (Tropic.Lin.ofGood _ _ _ qq28 _ _ _ qq320 qq321) 2
   have qq327 := fun (qq325 : ¬Tropic.Good qq13 true false qq32) => @Iff.mp (0 < qq221) (¬Tropic.Good qq13 true true qq221) (Tropic.Op.ltNot qq13 qq37 qq221) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good qq13 qq221 qq32 rfl _ _)
     (@Tropic.Step.sign_cover qq13 qq32 qq325))
   have qq344 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 35 qq33 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq67)
     (@Tropic.Mag.rightMark qq13 qq182 _ qq68 qq206)
   have qq345 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 35 qq33 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq2))) qq69 _ qq344
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq346 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq13 qq182 _ qq31 (@Tropic.Mag.leftMark qq13 qq182 _ qq35 (@Tropic.Mag.rootMark qq13 qq182)))
   have qq347 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 37 _ 37 rfl rfl) qq346
   have qq348 := @Iff.mp _ (¬Tropic.Cmp qq13 qq68 qq34 qq18) (@Iff.refl _) (@And.left _ _ (And.right qq74))
   have qq349 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 36 qq34 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 37 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq34) (Tropic.Step.cmp_z _ _ _ _ qq348)
     (Tropic.Mag.twoMark qq13 qq182)
   have qq350 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq70) _ (Tropic.Mag.plus _ _ _ _ qq347 _ qq349)
   have qq351 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 36 qq34 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (And.right qq74))) qq69 _ qq350
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq353 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq70) _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.marked qq13 qq38 qq182 qq24 _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl)
     (@Tropic.Mag.leftMark qq13 qq182 qq24 qq36 (Tropic.Mag.leftMark _ _ _ _ qq206))) _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq24 _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl)
     (Tropic.Step.cost_lb qq13 qq24) (Tropic.Step.cmp_z _ _ _ _ qq75) (Tropic.Mag.twoMark qq13 qq182)))
   have qq354 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) qq75 qq69 _ qq353 qq83
   have qq355 := @Iff.mp _ (¬Tropic.Cmp qq13 qq31 qq35 qq18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
   have qq356 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 39 _ 37 rfl rfl) (@Tropic.Mag.rightMark qq13 qq182 _ qq35 (@Tropic.Mag.rootMark qq13 qq182))
   have qq357 := @Iff.mp _ (¬Tropic.Cmp qq13 qq66 qq35 qq18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
   have qq358 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 39 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq35) (Tropic.Step.cmp_z _ _ _ _ qq357)
     (Tropic.Mag.twoMark qq13 qq182)
   have qq359 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq70) _ (Tropic.Mag.plus _ _ _ _ qq356 _ qq358)
   have qq360 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) qq355 qq69 _ qq359 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq362 := @Iff.mp _ (¬Tropic.Cmp qq13 qq35 qq36 qq18) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide qq2)))
   have qq363 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq70) _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.marked qq13 qq38 qq182 qq36 _ (@Tropic.spot_intro qq13 qq38 41 _ 37 rfl rfl) qq207) _
     (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq36 _ (Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 41 _ 37 rfl rfl) (@Tropic.Step.cost_lb qq13 qq36) (@Tropic.Step.cmp_z qq13 qq35 qq36 qq18 qq362)
     (Tropic.Mag.twoMark qq13 qq182)))
   have qq364 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) qq362 qq69 _ qq363 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   let qq372 := Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 (Tropic.Mag.join qq13 qq24 qq31) qq35) qq36) qq68) qq34
   have qq373 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _)) (Tropic.Step.cmp_link _ qq47 _ _ qq241 qq204)
     (Tropic.Mag.twoMark qq13 qq372)
   have qq395 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq13 qq372 _ qq68 (@Tropic.Mag.leftMark qq13 qq372 _ qq34 (@Tropic.Mag.rootMark qq13 qq372)))
   have qq396 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq395)
   have qq397 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 34 _ 37 rfl rfl) qq396
   have qq398 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq397 3) _ (@Tropic.Mag.times qq13 qq38 qq372 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq31 _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) _ _
     (@Tropic.spot_intro qq13 qq38 34 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq31) (Tropic.Step.cmp_z _ _ _ _ qq291) (Tropic.Mag.twoMark qq13 qq372)) 3)
   have qq401 := Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq308 qq311 (Tropic.Mag.twoMark qq13 qq372)
   have qq407 := fun (qq402 : ¬Tropic.Cmp qq13 qq47 (Slot.t s) qq31) => have qq403 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq402 :); have qq404 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq403 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) (@Tropic.Lin.ofGood qq13 qq38 _ _ _ _ _ qq320 qq321) :); have qq405 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ qq320 qq31 _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) _ _ qq209 (@Tropic.Op.subRow qq13 _ qq31))) _ qq404 :);
     (Tropic.Lin.finish qq13 qq38 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 37 27)) qq209 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))))) qq405 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot qq13 qq37 (Slot.t s)) (Slot.t_pos s)) :)
   have qq408 := Tropic.Mag.weak _ _ _ _ _ _ qq209 _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) (Classical.byContradiction qq407) qq212 (Tropic.Mag.twoMark qq13 qq372)
   have qq431 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq70) _ (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.marked qq13 qq38 qq372 qq35 _ (@Tropic.spot_intro qq13 qq38 39 _ 37 rfl rfl)
     (@Tropic.Mag.rightMark qq13 qq372 _ qq35 qq395)) _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq35 _ (Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 39 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq35)
     (Tropic.Step.cmp_z _ _ _ _ qq357) (Tropic.Mag.twoMark qq13 qq372)))
   have qq432 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 38 qq35 37 rfl rfl) qq355 qq69 _ qq431 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq433 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq13 qq372 _ qq68 (@Tropic.Mag.leftMark qq13 qq372 _ qq34 (@Tropic.Mag.rootMark qq13 qq372)))
   have qq434 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 41 _ 37 rfl rfl) qq433
   have qq435 := Tropic.Mag.plus _ _ _ _ qq434 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq36 _ (Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 41 _ 37 rfl rfl) (@Tropic.Step.cost_lb qq13 qq36)
     (@Tropic.Step.cmp_z qq13 qq35 qq36 qq18 qq362) (Tropic.Mag.twoMark qq13 qq372))
   have qq436 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq70) _ qq435
   have qq437 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 40 qq36 37 rfl rfl) qq362 qq69 _ qq436 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq439 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 35 qq33 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@And.right _ _ (@Settings.on_r qq3)) (Tropic.Step.cmp_z _ _ _ _ qq67)
     (@Tropic.Mag.rightMark qq13 qq372 _ qq68 (@Tropic.Mag.leftMark qq13 qq372 _ qq34 (@Tropic.Mag.rootMark qq13 qq372)))
   have qq440 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 35 qq33 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d qq2))) qq69 _ qq439
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq441 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq13 qq38 37 _ 37 rfl rfl) (@Tropic.Mag.rightMark qq13 qq372 _ qq34 (@Tropic.Mag.rootMark qq13 qq372))
   have qq442 := Tropic.Mag.plus _ _ _ _ qq441 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq34 _ (Tropic.spot_intro qq13 qq38 36 qq34 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 37 _ 37 rfl rfl) (Tropic.Step.cost_lb qq13 qq34)
     (Tropic.Step.cmp_z _ _ _ _ qq348) (Tropic.Mag.twoMark qq13 qq372))
   have qq443 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq70) _ qq442
   have qq444 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 36 qq34 37 rfl rfl) qq348 qq69 _ qq443 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
   have qq446 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq70) _ (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.marked qq13 qq38 qq372 qq24 _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl)
     (@Tropic.Mag.leftMark qq13 qq372 qq24 qq31 (Tropic.Mag.leftMark _ _ _ _ qq395))) _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq24 _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) _ _ (@Tropic.spot_intro qq13 qq38 11 _ 37 rfl rfl)
     (Tropic.Step.cost_lb qq13 qq24) (Tropic.Step.cmp_z _ _ _ _ qq75) (Tropic.Mag.twoMark qq13 qq372)))
   have qq447 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 12 qq24 37 rfl rfl) qq75 qq69 _ qq446 qq83
   have qq678 := @Iff.mp _ (¬Tropic.Cmp qq13 qq24 qq18 qq17) (@Iff.refl _) same
   have qq681 := Tropic.checked qq13 qq38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))))))) 37 rfl rfl
   have qq683 := fun (qq1 : ¬qq5 ≤ qq10) => have qq56 := (fun (qq54 : Tropic.Good qq13 false false qq20) => have qq55 := (@Iff.mpr _ (Tropic.Good qq13 true true qq20) (Tropic.Op.leSub qq13 qq19 qq14) (Tropic.Step.of_zero _ _ true qq54) :);
     (qq1 (Iff.mpr (@RTrop.le qq4 qq5 qq10) qq55) :) :); have qq62 := (fun (qq59 : qq19 = qq14) => have qq60 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq13 qq19 qq14) qq59) :); have qq61 := (@Iff.mpr _
     (Tropic.Good qq13 true true qq20) (Tropic.Op.leSub qq13 qq19 qq14) qq60 :); (qq1 (Iff.mpr (@RTrop.le qq4 qq5 qq10) qq61) :) :); have qq63 := (Tropic.Op.impApp _ _ (@Scale.R.gap qq4 qq5 qq10) (Iff.mpr (@Iff.refl _) qq62) :);
     have qq65 := (fun (qq58 : ¬Tropic.Cmp qq13 qq24 qq18 qq20) => @Iff.mp _ (¬¬Grow qq24 1 (qq19 - qq14)) (@Iff.refl _) qq63 (@Iff.mpr _ _ (@Iff.refl _) qq58) :); have qq103 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Classical.byContradiction qq65) qq69 qq102 :); have qq106 := (fun (qq53 : Tropic.Promo qq13 true qq20 qq22) =>
     have qq57 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq53) qq56 :); have qq104 := (Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq53) qq56 (Tropic.Mag.twoMark qq13 (Slack 600000000)) :); have qq105 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gap) qq57 _ (Tropic.Mag.plus _ _ _ _ qq103 _ qq104) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq105 :) :); have qq107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) qq106 :); have qq108 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq20 _ qq52)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))) qq107 :); have qq113 := (fun (qq110 : Tropic.Promo qq13 false qq20 qq17) => have qq111 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq110) qq56 :);
     have qq112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) same) qq111 _ (@Tropic.Mag.plus qq13 qq38 qq24 _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Classical.byContradiction qq65) qq69 (@Tropic.Mag.rootMark qq13 qq24)) _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq110) qq56 (@Tropic.Mag.twoMark qq13 qq24)))
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq112 :) :); have qq114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq113 :); have qq120 := (fun
     (qq118 : Tropic.Good qq13 true true qq20) => qq1 (@Iff.mpr _ _ (@RTrop.le qq4 qq5 qq10) (@Iff.mpr _ _ (Tropic.Op.leSub qq13 qq19 qq14) qq118)) :); have qq122 := (fun (qq50 : ¬Tropic.Promo qq13 true qq20 qq15) =>
     have qq115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq50 :); have qq116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 0)) qq114 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 3))) qq115 :); have qq117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 9)) qq109 _ qq116 :); (Tropic.Lin.finish qq13 qq38 true qq20 true (Tropic.Pack.spot (Nat.pow 37 4))
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot
     (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
     (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))))) (Tropic.Lin.plus _ _ _ _ _ qq108 _ qq117) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq120 :) :); have qq123 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq122) :); have qq125 := (fun (qq49 : ¬Tropic.Cmp qq13 qq24 qq18 qq15) => have qq124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq49 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq20 _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Classical.byContradiction qq65) qq69 (@Tropic.Mag.rootMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq15 _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq123 qq56 (@Tropic.Mag.twoMark qq13 qq24))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq124 :) :); have qq127 := (fun (qq48 : Tropic.Cmp qq13 qq24 qq9 qq18) =>
     @Iff.mp _ (¬Tropic.Cmp qq13 qq24 qq18 qq15) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx qq4 qq9) qq48) (Classical.byContradiction qq125) :); have qq467 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction qq122) :); have qq473 := (fun (qq129 : Tropic.Promo qq13 true qq20 qq19) => have qq132 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq129) qq56 :);
     have qq133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Scale.R.mod qq4 qq5) qq132 (Tropic.Mag.rootMark qq13 qq24) :);
     have qq134 := (Tropic.Mag.weak _ _ _ qq47 _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq129) qq56 (Tropic.Mag.twoMark qq13 qq24) :);
     have qq139 := (fun (qq137 : Tropic.Cmp qq13 qq47 qq9 qq19) => have qq138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _
     (@Tropic.Mag.plus qq13 qq38 qq24 _ qq133 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq19 _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq137
     (@Tropic.Step.cmp_z qq13 qq24 qq9 qq18 qq127) (Tropic.Mag.twoMark qq13 qq24))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq138 :) :); have qq140 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq139 :); have qq141 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq9 _ qq136) (Tropic.Pack.spot (Nat.pow 37 6)) qq140 :); have qq145 := (fun
     (qq142 : Tropic.Cmp qq13 qq47 qq9 qq20) => have qq143 := (Tropic.Mag.plus _ _ _ _ qq133 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ qq134 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq20 _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq142 (@Tropic.Step.cmp_z qq13 qq24 qq9 qq18 qq127) (Tropic.Mag.twoMark qq13 qq24))) :); have qq144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq143 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq144 :) :); have qq146 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq145 :); have qq150 := (fun (qq135 : ¬Tropic.Cmp qq13 qq47 qq9 qq15) => have qq147 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq135 :);
     have qq148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq146 (Tropic.Pack.spot (Nat.pow 37 3)) qq147 :); (Tropic.Lin.finish qq13 qq38 false qq9 false (Tropic.Pack.spot (Nat.pow 37 2))
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.spot
     (Nat.pow 37 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.spot (Nat.pow 37 3)))) (Tropic.Lin.plus _ _ _ _ _ qq141 _ qq148) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl)
     (Tropic.Step.cmp_z _ _ _ _ qq127) :) :); have qq151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq150)
     (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq24) :); have qq155 := (fun (qq131 : Tropic.Cmp qq13 qq47 qq15 qq20) => have qq152 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq131 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24) :); have qq153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq133 _ qq134) _
     (Tropic.Mag.plus _ _ _ _ qq151 _ qq152) :); have qq154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq153
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq154 :) :); have qq156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq155 :); have qq157 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq15 _ qq45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq156 :); have qq161 := (fun (qq158 : Tropic.Promo qq13 false qq15 qq22) => have qq159 := (Tropic.Step.cmp_link _ qq47 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq158) (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) gap) qq159 _ (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.strong qq13 qq38 _ qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _
     (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.weak qq13 qq38 _ qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq150)
     (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 (Slack 600000000))) _ (@Tropic.Mag.weak qq13 qq38 _ qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq22 _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ qq158) (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 (Slack 600000000))))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq160 :) :);
     have qq162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) qq161 :); have qq171 := (fun (qq169 : ¬Tropic.Good qq13 true false qq19) => Tropic.Step.promo_sign _ _ _ _ qq129
     (Tropic.Step.sign_cover _ _ qq169) :); have qq172 := (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Classical.byContradiction qq171) :); have qq173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 47))) qq168 (Tropic.Pack.spot (Nat.pow 37 6)) qq172 :); have qq174 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq23 _ qq166) _ qq173 :); have qq295 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq150) (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq182) :);
     have qq400 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq150) (Tropic.Step.cmp_z _ _ _ _ qq127)
     (Tropic.Mag.twoMark qq13 qq372) :); have qq409 := (Tropic.Mag.plus _ _ _ _ qq400 _ (Tropic.Mag.plus _ _ _ _ qq401 _ qq408) :); have qq462 := (fun (qq163 : Tropic.Cmp qq13 qq47 qq15 qq23) =>
     have qq176 := (Tropic.Step.cmp_link _ _ _ _ qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq177 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq13 qq22 qq37) true (Tropic.Op.maxComp qq13 qq21 qq37 qq176) :);
     have qq340 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq182) :);
     have qq366 := (fun (qq178 : Tropic.Promo qq13 true qq23 qq6) => have qq180 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq178) qq176 :); have qq181 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) _ _ qq179 _ _ (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) rfl qq180 :); have qq216 := (fun (qq213 : Tropic.Good qq13 false false (Slot.nu s)) =>
     have qq214 := (Tropic.Step.prod_right qq13 y (Slot.nu s) qq6 rfl qq213 :); (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq178) qq176 qq214 :) :); have qq217 := (Tropic.Step.prod_nz qq13 (Slot.t s)
     (Slot.nu s) qq25 rfl qq212 qq216 :); have qq218 := (Tropic.Mag.ofMul _ _ _ _ qq209 _ _ qq179 _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) rfl qq217 :); have qq219 := (Tropic.Mag.ofUnit _ _ qq182 _
     (Tropic.Mag.negUnit _ _ _ qq218) :); have qq220 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq181) _ (Tropic.Mag.plus _ _ _ _ qq208 _ qq219) :); have qq260 := (fun (qq258 : ¬Tropic.Good qq13 true false (Slot.nu s)) =>
     have qq259 := (Tropic.Step.prod_sign qq13 y (Slot.nu s) qq6 rfl false true (@And.left _ _ (@And.left _ _ hy)) (Tropic.Step.sign_cover _ _ qq258) :); (Tropic.Step.promo_sign _ _ _ _ qq178 qq259 :) :);
     have qq261 := (Tropic.Step.prod_sign qq13 (Slot.t s) (Slot.nu s) qq25 rfl false false (Classical.byContradiction qq257) (Classical.byContradiction qq260) :); have qq263 := (fun (qq254 : Tropic.Good qq13 true true qq25) =>
     Tropic.Step.prod_nz qq13 (Slot.t s) (Slot.nu s) qq25 rfl qq212 qq216 (Tropic.Step.sign_zero _ _ qq261 qq254) :); have qq265 := (fun (qq242 : ¬Tropic.Cmp qq13 qq47 qq25 (Slot.self s)) =>
     have qq248 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq224 qq242 :); have qq249 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) qq248 2 :); have qq253 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq25 _ qq247) _ (Tropic.Lin.plus _ _ _ _ _ qq249 _ qq252) :); (Tropic.Lin.finish qq13 qq38 true qq25 true (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 16)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) 2))) qq253 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq263 :) :); have qq266 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq265) qq217 :);
     have qq271 := (Tropic.Lin.ofGood _ _ _ (Slot.self s) false _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) qq261 :); have qq274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) qq271 _ qq273 :);
     have qq275 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ qq247) _ qq274 :); have qq277 := (fun (qq270 : ¬Tropic.Good qq13 true false (Slot.self s)) => Tropic.Lin.finish qq13 qq38 true (Slot.self s) false
     (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 16)) 1)))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 16)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) 2))) qq275 1 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq270 :); have qq278 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false false
     (Classical.byContradiction qq269) (Classical.byContradiction qq277) :); have qq281 := (fun (qq231 : Tropic.Good qq13 true true (Slot.self s)) => have qq279 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false true
     (Classical.byContradiction qq269) qq231 :); (Tropic.Step.prod_nz qq13 qq7 (Slot.self s) qq8 rfl (Tropic.Step.cmp_link _ qq47 _ _ qq241 qq204) qq266 (Tropic.Step.sign_zero _ _ qq278 qq279) :) :); have qq283 := (fun
     (qq223 : ¬Tropic.Promo qq13 true (Slot.self s) qq30) => have qq225 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq223 :); have qq229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 24))) qq225 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) qq228 :); have qq230 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _
     (@Tropic.spot_intro qq13 qq38 23 _ 37 rfl rfl) qq30 _ (@Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) _ _ qq224 (@Tropic.Op.subRow qq13 _ qq30))) _ qq229 :); (Tropic.Lin.finish qq13 qq38 true (Slot.self s) true (Tropic.Pack.spot
     (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))))) qq230 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq281 :) :); have qq284 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq283) :); have qq287 := (fun (qq222 : Tropic.Good qq13 false false qq29) => have qq285 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq222 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq284 qq266 qq285 :) :); have qq288 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) (Tropic.Op.divRow qq13 qq28 qq221) qq287 :); have qq289 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq288) _ (@Tropic.Mag.ofUnit qq13 qq38 qq182 _
     (@Tropic.Mag.ofMul qq13 qq38 _ _ qq209 qq29 _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) rfl (@Tropic.Step.cmp_link qq13 qq47 _ qq30 qq284 qq266))) :);
     have qq294 := (Tropic.Mag.plus _ _ _ _ qq220 _ (Tropic.Mag.plus _ _ _ _ qq289 _ qq293) :); have qq296 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) _ _ qq224 (Classical.byContradiction qq265) qq217
     (Tropic.Mag.twoMark qq13 qq182) :); have qq313 := (Tropic.Mag.plus _ _ _ _ qq295 _ (Tropic.Mag.plus _ _ _ _ qq296 _ qq312) :); have qq331 := (fun (qq324 : Tropic.Good qq13 true true qq28) =>
     have qq328 := (Tropic.Step.prod_sign qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) true false qq324 (Classical.byContradiction qq327) :); have qq329 := (Tropic.Step.prod_sign qq13 (Slot.t s) qq29 qq30 rfl false true
     (Classical.byContradiction qq257) qq328 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq283) qq329 :) :); have qq333 := (fun (qq314 : ¬Tropic.Cmp qq13 qq47 qq28 qq31) =>
     have qq318 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq314 :); have qq319 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq318 2 :);
     have qq323 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq28 _ qq317) _ (Tropic.Lin.plus _ _ _ _ _ qq319 _ qq322) :); (Tropic.Lin.finish qq13 qq38 true qq28 true (Tropic.Pack.spot (Nat.pow 37 28))
     (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 27)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 27)) 2))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) qq323 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq331 :) :); have qq338 := (fun
     (qq334 : Tropic.Good qq13 false false qq28) => have qq335 := (Tropic.Step.prod_left qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) qq334 :); have qq336 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq335 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq284 qq266 qq336 :) :); have qq339 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl)
     (Classical.byContradiction qq333) qq338 (Tropic.Mag.twoMark qq13 qq182) :); have qq341 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 _ _ qq224 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq284 qq266 (Tropic.Mag.twoMark qq13 qq182)) _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq6 _
     (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq178) qq176 (Tropic.Mag.twoMark qq13 qq182))) _ (Tropic.Mag.plus _ _ _ _ qq339 _ qq340) :); have qq342 := (Tropic.Mag.plus _ _ _ _ qq294 _
     (Tropic.Mag.plus _ _ _ _ qq313 _ qq341) :); have qq343 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq342
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); have qq352 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq343 qq345) qq351 :); have qq361 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq352 qq354) qq360 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq361 qq364) :) :); have qq367 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) qq366 :); have qq368 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 46))) (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ qq175 qq177) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31))) qq367 :); have qq427 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq372) :); have qq449 := (fun
     (qq369 : Tropic.Promo qq13 true qq23 qq8) => have qq370 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq369) qq176 :); have qq371 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) _ _ qq224 _ _ (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) rfl qq370 :); have qq381 := (fun (qq379 : Tropic.Good qq13 true true (Slot.self s)) =>
     have qq380 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false true (Classical.byContradiction qq269) qq379 :); (Tropic.Step.promo_sign _ _ _ _ qq369 qq380 :) :); have qq383 := (fun (qq375 : ¬Tropic.Promo qq13 true
     (Slot.self s) qq30) => have qq376 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq375 :); have qq377 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) qq376
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) qq228 :); have qq378 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ qq226 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) _ _ qq224 (@Tropic.Op.subRow qq13 _ qq30))) _ qq377 :); (Tropic.Lin.finish qq13 qq38 true (Slot.self s) true (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 23))))) qq378 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq381 :) :); have qq384 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq383) :); have qq388 := (fun
     (qq385 : Tropic.Good qq13 false false (Slot.self s)) => have qq386 := (Tropic.Step.prod_right qq13 qq7 (Slot.self s) qq8 rfl qq385 :); (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq369) qq176 qq386 :) :);
     have qq391 := (fun (qq374 : Tropic.Good qq13 false false qq29) => have qq389 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq374 :); (Tropic.Step.cmp_link _ qq47 _ _ qq384 qq388 qq389 :) :);
     have qq392 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl)
     (Tropic.Op.divRow qq13 qq28 qq221) qq391 :); have qq393 := (Tropic.Mag.plus _ _ _ _ qq373 _ (Tropic.Mag.ofUnit _ _ qq372 _ qq392) :); have qq394 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq371) _ qq393 :);
     have qq399 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq38 qq372 _ (@Tropic.Mag.ofMul qq13 qq38 _ _ qq209 qq29 _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) rfl
     (@Tropic.Step.cmp_link qq13 qq47 _ qq30 qq384 qq388))) _ qq398 :); have qq418 := (fun (qq414 : Tropic.Good qq13 true true qq28) => have qq415 := (Tropic.Step.prod_sign qq13 qq28 qq32 qq29
     (Tropic.Op.divRow qq13 qq28 qq221) true false qq414 (Classical.byContradiction qq327) :); have qq416 := (Tropic.Step.prod_sign qq13 (Slot.t s) qq29 qq30 rfl false true (Classical.byContradiction qq257) qq415 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq383) qq416 :) :); have qq420 := (fun (qq410 : ¬Tropic.Cmp qq13 qq47 qq28 qq31) => have qq411 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq410 :); have qq412 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq411 2 :); have qq413 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq28 _ qq317) _ (Tropic.Lin.plus _ _ _ _ _ qq412 _ qq322) :); (Tropic.Lin.finish qq13 qq38 true qq28 true (Tropic.Pack.spot (Nat.pow 37 28)) (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27)))) 2) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 27)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) qq413 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq418 :) :); have qq425 := (fun (qq421 : Tropic.Good qq13 false false qq28) =>
     have qq422 := (Tropic.Step.prod_left qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) qq421 :); have qq423 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq422 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq384 qq388 qq423 :) :); have qq426 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl)
     (Classical.byContradiction qq420) qq425 (Tropic.Mag.twoMark qq13 qq372) :); have qq428 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 _ _ qq224 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq384 qq388 (Tropic.Mag.twoMark qq13 qq372)) _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq8 _
     (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq369) qq176 (Tropic.Mag.twoMark qq13 qq372))) _ (Tropic.Mag.plus _ _ _ _ qq426 _ qq427) :); have qq429 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq394 _ qq399) _ (Tropic.Mag.plus _ _ _ _ qq409 _ qq428) :); have qq430 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq429 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); have qq438 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq430 qq432) qq437 :);
     have qq445 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq438 qq440) qq444 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq445 qq447) :) :); have qq450 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) qq449 :); have qq457 := (fun (qq454 : Tropic.Good qq13 true true qq23) => have qq455 := (Tropic.Step.sign_zero _ qq23 (Tropic.Op.maxX qq13 qq21 qq37) qq454 :);
     (Tropic.Step.cmp_link _ _ _ _ qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) qq455 :) :); have qq459 := (fun (qq164 : ¬Tropic.Promo qq13 false qq23 qq17) => have qq451 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq164 :); have qq452 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) qq450 (Tropic.Pack.spot (Nat.pow 37 0)) qq451 :);
     have qq453 := (Tropic.Lin.plus _ _ _ _ _ qq174 _ (Tropic.Lin.plus _ _ _ _ _ qq368 _ qq452) :); (Tropic.Lin.finish qq13 qq38 true qq23 true (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 46)) (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 31)) (Tropic.Pack.spot
     (Nat.pow 37 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 46)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.spot (Nat.pow 37 0))))) qq453 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq457 :) :);
     have qq460 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq459) :); have qq461 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) same) (Tropic.Step.cmp_link _ qq47 _ _ qq460 qq176) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.strong qq13 qq38 qq24 qq24 qq18 _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ qq151) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq23 _
     (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq460 qq176 (Tropic.Mag.twoMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq163 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24)))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq461 :) :); have qq463 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq462 :); have qq469 := (fun (qq130 : ¬Tropic.Promo qq13 true qq15 qq17) =>
     have qq464 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq130 :); have qq465 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) qq463 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 0))) qq464 :); have qq466 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) qq162 _ qq465 :); (Tropic.Lin.finish qq13 qq38 true qq15 true (Tropic.Pack.spot (Nat.pow 37 3))
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot
     (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))))) (Tropic.Lin.plus _ _ _ _ _ qq157 _ qq466) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq467 :) :); have qq470 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq469) :); have qq471 := (Tropic.Step.cmp_link _ qq47 _ _ qq470 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq472 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) same) qq471 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.strong qq13 qq38 qq24 qq24 qq18 _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ qq151 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq470 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24)))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq472 :) :); have qq474 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq473 :); have qq479 := (fun (qq128 : ¬Tropic.Promo qq13 false qq20 qq14) =>
     have qq475 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq128 :); have qq476 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) qq474 (Tropic.Pack.spot
     (Nat.pow 37 5)) qq475 :); have qq477 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ qq20 _ (@Tropic.Lin.rzNeg qq13 qq38 _ qq39)) _ qq476 :); (Tropic.Lin.finish qq13 qq38 true qq20 true (Tropic.Pack.spot (Nat.pow 37 4))
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.spot (Nat.pow 37 5)))) qq477 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq120 :) :); have qq480 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq479) :); have qq481 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Scale.R.mod qq4 qq10)
     (Tropic.Step.cmp_link _ qq47 _ _ qq480 qq56) (Tropic.Mag.rootMark qq13 qq24) :); have qq485 := (fun (qq483 : Tropic.Cmp qq13 qq47 qq9 qq19) => have qq484 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq24 qq19 _
     (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Scale.R.mod qq4 qq5) (@Tropic.Step.cmp_link qq13 qq47 qq9 qq19 qq483 (Tropic.Step.cmp_z _ _ _ _ qq127))
     (Tropic.Mag.rootMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq19 _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq483 (Tropic.Step.cmp_z _ _ _ _ qq127)
     (Tropic.Mag.twoMark qq13 qq24))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq484 :) :); have qq486 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq485 :);
     have qq487 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq9 _ qq136) (Tropic.Pack.spot (Nat.pow 37 6)) qq486 :); have qq490 := (fun (qq488 : Tropic.Cmp qq13 qq47 qq9 qq20) => have qq489 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ qq481 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq20 _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq14 _ (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq480 qq56 (Tropic.Mag.twoMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq488 (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq24)))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq489 :) :); have qq491 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq490 :); have qq495 := (fun (qq482 : ¬Tropic.Cmp qq13 qq47 qq9 qq15) =>
     have qq492 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq482 :); have qq493 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq491 (Tropic.Pack.spot
     (Nat.pow 37 3)) qq492 :); (Tropic.Lin.finish qq13 qq38 false qq9 false (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
     (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.spot (Nat.pow 37 3))))
     (Tropic.Lin.plus _ _ _ _ _ qq487 _ qq493) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq127) :) :); have qq496 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq495) (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq24) :); have qq499 := (fun (qq46 : Tropic.Cmp qq13 qq47 qq15 qq20) =>
     have qq497 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq481 _ qq496) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq20 _ (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq14 _
     (Tropic.spot_intro qq13 qq38 5 qq14 37 rfl rfl) qq480 qq56 (Tropic.Mag.twoMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq20 _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq46 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24))) :); have qq498 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq497 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq498 :) :); have qq500 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro qq13 qq38 4 qq20 37 rfl rfl) qq499 :); have qq501 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq15 _ qq45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) qq500 :); have qq505 := (fun
     (qq502 : Tropic.Promo qq13 false qq15 qq22) => have qq503 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq502) (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq504 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) gap) qq503 _ (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.strong qq13 qq38 _ qq24 qq18 _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ (@Tropic.Mag.plus qq13 qq38 _ _ (@Tropic.Mag.weak qq13 qq38 _ qq47 qq9 _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq495) (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 (Slack 600000000))) _
     (@Tropic.Mag.weak qq13 qq38 _ qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq22 _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq502) (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56)
     (Tropic.Mag.twoMark qq13 (Slack 600000000))))) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq504 :) :); have qq506 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 10 qq22 37 rfl rfl) qq505 :);
     have qq669 := (fun (qq507 : Tropic.Cmp qq13 qq47 qq15 qq23) => have qq515 := (Tropic.Step.cmp_link _ _ _ _ qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq516 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq13 qq22 qq37) true
     (Tropic.Op.maxComp qq13 qq21 qq37 qq515) :); have qq581 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507
     (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq182) :); have qq588 := (fun (qq517 : Tropic.Promo qq13 true qq23 qq6) => have qq518 := (Tropic.Step.cmp_link _ qq47 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq517) qq515 :); have qq519 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 29 y 37 rfl rfl) _ _ qq179 _ _ (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) rfl qq518 :); have qq523 := (fun
     (qq520 : Tropic.Good qq13 false false (Slot.nu s)) => have qq521 := (Tropic.Step.prod_right qq13 y (Slot.nu s) qq6 rfl qq520 :); (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq517) qq515 qq521 :) :);
     have qq524 := (Tropic.Step.prod_nz qq13 (Slot.t s) (Slot.nu s) qq25 rfl qq212 qq523 :); have qq525 := (Tropic.Mag.ofMul _ _ _ _ qq209 _ _ qq179 _ _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) rfl qq524 :);
     have qq526 := (Tropic.Mag.ofUnit _ _ qq182 _ (Tropic.Mag.negUnit _ _ _ qq525) :); have qq527 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq519) _ (Tropic.Mag.plus _ _ _ _ qq208 _ qq526) :); have qq541 := (fun
     (qq539 : ¬Tropic.Good qq13 true false (Slot.nu s)) => have qq540 := (Tropic.Step.prod_sign qq13 y (Slot.nu s) qq6 rfl false true (@And.left _ _ (@And.left _ _ hy)) (Tropic.Step.sign_cover _ _ qq539) :);
     (Tropic.Step.promo_sign _ _ _ _ qq517 qq540 :) :); have qq542 := (Tropic.Step.prod_sign qq13 (Slot.t s) (Slot.nu s) qq25 rfl false false (Classical.byContradiction qq257) (Classical.byContradiction qq541) :); have qq544 := (fun
     (qq538 : Tropic.Good qq13 true true qq25) => Tropic.Step.prod_nz qq13 (Slot.t s) (Slot.nu s) qq25 rfl qq212 qq523 (Tropic.Step.sign_zero _ _ qq542 qq538) :); have qq546 := (fun (qq534 : ¬Tropic.Cmp qq13 qq47 qq25 (Slot.self s)) =>
     have qq535 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq224 qq534 :); have qq536 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) qq535 2 :); have qq537 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true qq25 _ qq247) _ (Tropic.Lin.plus _ _ _ _ _ qq536 _ qq252) :); (Tropic.Lin.finish qq13 qq38 true qq25 true (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 16)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) 2))) qq537 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq544 :) :); have qq547 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq546) qq524 :);
     have qq550 := (fun (qq548 : ¬Tropic.Good qq13 true false (Slot.self s)) => Tropic.Lin.finish qq13 qq38 true (Slot.self s) false (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 16)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17))
     (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) 2)))
     (@Tropic.Lin.plus qq13 qq38 _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ qq247) _ (@Tropic.Lin.plus qq13 qq38 _ _ _ (@Tropic.Lin.ofGood qq13 qq38 _ _ _ qq25 _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) qq542) _ qq273)) 1
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq548 :); have qq551 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false false (Classical.byContradiction qq269) (Classical.byContradiction qq550) :); have qq554 := (fun
     (qq533 : Tropic.Good qq13 true true (Slot.self s)) => have qq552 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false true (Classical.byContradiction qq269) qq533 :); (Tropic.Step.prod_nz qq13 qq7 (Slot.self s) qq8 rfl
     (Tropic.Step.cmp_link _ qq47 _ _ qq241 qq204) qq547 (Tropic.Step.sign_zero _ _ qq551 qq552) :) :); have qq556 := (fun (qq529 : ¬Tropic.Promo qq13 true (Slot.self s) qq30) => have qq530 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq529 :); have qq531 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) qq530 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) qq228 :);
     have qq532 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ qq226 qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) _ _ qq224 (@Tropic.Op.subRow qq13 _ qq30))) _ qq531 :);
     (Tropic.Lin.finish qq13 qq38 true (Slot.self s) true (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))))) qq532 0
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq554 :) :); have qq557 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq556) :); have qq560 := (fun (qq528 : Tropic.Good qq13 false false qq29) =>
     have qq558 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq528 :); (Tropic.Step.cmp_link _ qq47 _ _ qq557 qq547 qq558 :) :); have qq561 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) (Tropic.Op.divRow qq13 qq28 qq221) qq560 :); have qq562 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq182 _ qq561) _
     (@Tropic.Mag.ofUnit qq13 qq38 qq182 _ (@Tropic.Mag.ofMul qq13 qq38 _ _ qq209 qq29 _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) rfl
     (@Tropic.Step.cmp_link qq13 qq47 _ qq30 qq557 qq547))) :); have qq563 := (Tropic.Mag.plus _ _ _ _ qq527 _ (Tropic.Mag.plus _ _ _ _ qq562 _ qq293) :); have qq572 := (fun (qq568 : Tropic.Good qq13 true true qq28) =>
     have qq569 := (Tropic.Step.prod_sign qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) true false qq568 (Classical.byContradiction qq327) :); have qq570 := (Tropic.Step.prod_sign qq13 (Slot.t s) qq29 qq30 rfl false true
     (Classical.byContradiction qq257) qq569 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq556) qq570 :) :); have qq574 := (fun (qq564 : ¬Tropic.Cmp qq13 qq47 qq28 qq31) =>
     have qq565 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq564 :); have qq566 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq565 2 :);
     have qq567 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq28 _ qq317) _ (Tropic.Lin.plus _ _ _ _ _ qq566 _ qq322) :); (Tropic.Lin.finish qq13 qq38 true qq28 true (Tropic.Pack.spot (Nat.pow 37 28))
     (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 27)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 27)) 2))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) qq567 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq572 :) :); have qq579 := (fun
     (qq575 : Tropic.Good qq13 false false qq28) => have qq576 := (Tropic.Step.prod_left qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) qq575 :); have qq577 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq576 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq557 qq547 qq577 :) :); have qq580 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl)
     (Classical.byContradiction qq574) qq579 (Tropic.Mag.twoMark qq13 qq182) :); have qq582 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 _ _ qq224 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq557 qq547 (Tropic.Mag.twoMark qq13 qq182)) _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq6 _
     (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq517) qq515 (Tropic.Mag.twoMark qq13 qq182))) _ (Tropic.Mag.plus _ _ _ _ qq580 _ qq581) :); have qq583 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq495)
     (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq182)) _ (@Tropic.Mag.plus qq13 qq38 qq182 _ (@Tropic.Mag.weak qq13 qq38 qq182 qq47 qq25 _ (Tropic.spot_intro qq13 qq38 16 qq25 37 rfl rfl) _ _ qq224
     (Classical.byContradiction qq546) qq524 (Tropic.Mag.twoMark qq13 qq182)) _ qq312)) _ qq582 :); have qq584 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ (Tropic.Mag.plus _ _ _ _ qq563 _ qq583) (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); have qq585 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ qq584 qq345) qq351 :); have qq586 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq585 qq354) qq360 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq586 qq364) :) :);
     have qq589 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 31 qq6 37 rfl rfl) qq588 :); have qq590 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 46)))
     (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ qq175 qq516) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31))) qq589 :); have qq633 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq372) :); have qq641 := (fun (qq591 : Tropic.Promo qq13 true qq23 qq8) =>
     have qq592 := (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq591) qq515 :); have qq593 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 20 qq7 37 rfl rfl) _ _ qq224 _ _
     (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) rfl qq592 :); have qq601 := (fun (qq599 : Tropic.Good qq13 true true (Slot.self s)) => have qq600 := (Tropic.Step.prod_sign qq13 qq7 (Slot.self s) qq8 rfl false true
     (Classical.byContradiction qq269) qq599 :); (Tropic.Step.promo_sign _ _ _ _ qq591 qq600 :) :); have qq603 := (fun (qq595 : ¬Tropic.Promo qq13 true (Slot.self s) qq30) => have qq596 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq595 :); have qq597 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) qq596 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))) qq228 :);
     have qq598 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq13 qq38 _ _ _ (@Tropic.Lin.radd qq13 qq38 _ _ qq226 qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) _ _ qq224 (@Tropic.Op.subRow qq13 _ qq30))) _ qq597 :);
     (Tropic.Lin.finish qq13 qq38 true (Slot.self s) true (Tropic.Pack.spot (Nat.pow 37 18)) qq224 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 23)) (Tropic.Pack.spot (Nat.pow 37 24)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 23))))) qq598 0
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq601 :) :); have qq604 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq603) :); have qq608 := (fun (qq605 : Tropic.Good qq13 false false (Slot.self s)) =>
     have qq606 := (Tropic.Step.prod_right qq13 qq7 (Slot.self s) qq8 rfl qq605 :); (Tropic.Step.cmp_link _ qq47 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq591) qq515 qq606 :) :); have qq611 := (fun (qq594 : Tropic.Good qq13 false false qq29) =>
     have qq609 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq594 :); (Tropic.Step.cmp_link _ qq47 _ _ qq604 qq608 qq609 :) :); have qq612 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 32 qq32 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) (Tropic.Op.divRow qq13 qq28 qq221) qq611 :); have qq613 := (Tropic.Mag.plus _ _ _ _ qq373 _ (Tropic.Mag.ofUnit _ _ qq372 _ qq612) :);
     have qq614 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ qq372 _ qq593) _ qq613 :); have qq615 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq13 qq38 qq372 _ (@Tropic.Mag.ofMul qq13 qq38 _ _ qq209 qq29 _
     (Tropic.spot_intro qq13 qq38 33 qq29 37 rfl rfl) qq30 _ (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) rfl (@Tropic.Step.cmp_link qq13 qq47 _ qq30 qq604 qq608))) _ qq398 :); have qq624 := (fun
     (qq620 : Tropic.Good qq13 true true qq28) => have qq621 := (Tropic.Step.prod_sign qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) true false qq620 (Classical.byContradiction qq327) :); have qq622 := (Tropic.Step.prod_sign qq13
     (Slot.t s) qq29 qq30 rfl false true (Classical.byContradiction qq257) qq621 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq603) qq622 :) :); have qq626 := (fun (qq616 : ¬Tropic.Cmp qq13 qq47 qq28 qq31) =>
     have qq617 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl) qq616 :); have qq618 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) qq617 2 :);
     have qq619 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq28 _ qq317) _ (Tropic.Lin.plus _ _ _ _ _ qq618 _ qq322) :); (Tropic.Lin.finish qq13 qq38 true qq28 true (Tropic.Pack.spot (Nat.pow 37 28))
     (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 27)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 27)) 2))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) 2))) qq619 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq624 :) :); have qq631 := (fun
     (qq627 : Tropic.Good qq13 false false qq28) => have qq628 := (Tropic.Step.prod_left qq13 qq28 qq32 qq29 (Tropic.Op.divRow qq13 qq28 qq221) qq627 :); have qq629 := (Tropic.Step.prod_right qq13 (Slot.t s) qq29 qq30 rfl qq628 :);
     (Tropic.Step.cmp_link _ qq47 _ _ qq604 qq608 qq629 :) :); have qq632 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 28 qq28 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 26 qq31 37 rfl rfl)
     (Classical.byContradiction qq626) qq631 (Tropic.Mag.twoMark qq13 qq372) :); have qq634 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 _ _ qq224 qq30 _
     (Tropic.spot_intro qq13 qq38 24 qq30 37 rfl rfl) qq604 qq608 (Tropic.Mag.twoMark qq13 qq372)) _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq8 _
     (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq591) qq515 (Tropic.Mag.twoMark qq13 qq372))) _ (Tropic.Mag.plus _ _ _ _ qq632 _ qq633) :); have qq635 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus qq13 qq38 qq372 _ (@Tropic.Mag.weak qq13 qq38 qq372 qq47 qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) (Classical.byContradiction qq495)
     (Tropic.Step.cmp_z _ _ _ _ qq127) (Tropic.Mag.twoMark qq13 qq372)) _ (Tropic.Mag.plus _ _ _ _ qq401 _ qq408)) _ qq634 :); have qq636 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq614 _ qq615) _ qq635 :);
     have qq637 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq636 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     have qq638 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq637 qq432) qq437 :); have qq639 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq638 qq440) qq444 :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ qq639 qq447) :) :); have qq642 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 45 qq8 37 rfl rfl) qq641 :); have qq649 := (fun (qq646 : Tropic.Good qq13 true true qq23) =>
     have qq647 := (Tropic.Step.sign_zero _ qq23 (Tropic.Op.maxX qq13 qq21 qq37) qq646 :); (Tropic.Step.cmp_link _ _ _ _ qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) qq647 :) :); have qq654 := (fun
     (qq510 : Tropic.Good qq13 false false qq19) => have qq512 := (Tropic.Lin.ofGood _ _ _ qq23 _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) (Tropic.Step.of_zero qq13 qq19 false qq510) :); have qq513 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 47))) qq168 (Tropic.Pack.spot (Nat.pow 37 6)) qq512 :); have qq514 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq23 _ qq166) _ qq513 :); have qq651 := (fun
     (qq511 : ¬Tropic.Promo qq13 false qq23 qq17) => have qq643 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq511 :); have qq644 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 45))) qq642 (Tropic.Pack.spot (Nat.pow 37 0)) qq643 :); have qq645 := (Tropic.Lin.plus _ _ _ _ _ qq514 _ (Tropic.Lin.plus _ _ _ _ _ qq590 _ qq644) :); (Tropic.Lin.finish qq13 qq38 true qq23 true (Tropic.Pack.spot
     (Nat.pow 37 9)) (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot
     (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 46)) (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 31)) (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.spot
     (Nat.pow 37 0))))) qq645 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq649 :) :); have qq652 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq651) :); have qq653 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) same) (Tropic.Step.cmp_link _ qq47 _ _ qq652 qq515) _ (@Tropic.Mag.plus qq13 qq38 qq24 _
     (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.strong qq13 qq38 qq24 qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ qq496) _
     (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq652 qq515 (Tropic.Mag.twoMark qq13 qq24)) _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24))))
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq653 :) :); have qq655 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl)
     (@Scale.R.mod qq4 qq5) qq654 (Tropic.Mag.rootMark qq13 qq24) :); have qq658 := (fun (qq509 : Tropic.Cmp qq13 qq47 qq23 qq19) => have qq656 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq655 _ qq496) _
     (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56)
     (Tropic.Mag.twoMark qq13 qq24)) _ (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq19 _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq509 qq515 (Tropic.Mag.twoMark qq13 qq24))) :);
     have qq657 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 _ qq656 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq657 :) :); have qq659 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq13 qq38 6 qq19 37 rfl rfl) qq658 :); have qq660 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 47))) qq168 (Tropic.Pack.spot (Nat.pow 37 6)) qq659 :); have qq661 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq23 _ qq166) _ qq660 :); have qq666 := (fun (qq508 : ¬Tropic.Promo qq13 false qq23 qq17) =>
     have qq662 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq508 :); have qq663 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) qq642 (Tropic.Pack.spot
     (Nat.pow 37 0)) qq662 :); have qq664 := (Tropic.Lin.plus _ _ _ _ _ qq661 _ (Tropic.Lin.plus _ _ _ _ _ qq590 _ qq663) :); (Tropic.Lin.finish qq13 qq38 true qq23 true (Tropic.Pack.spot (Nat.pow 37 9))
     (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 46)) (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 37 31)) (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot
     (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 47))) (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 45))) (Tropic.Pack.spot (Nat.pow 37 0))))) qq664 0
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq649 :) :); have qq667 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq666) :); have qq668 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) same) (Tropic.Step.cmp_link _ qq47 _ _ qq667 qq515) _ (@Tropic.Mag.plus qq13 qq38 qq24 _ (@Tropic.Mag.plus qq13 qq38 qq24 _
     (@Tropic.Mag.strong qq13 qq38 qq24 qq24 qq18 _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq9 _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69) _ qq496) _ (@Tropic.Mag.plus qq13 qq38 qq24 _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq667 qq515 (Tropic.Mag.twoMark qq13 qq24)) _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq23 _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq507 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24))))
     (@Tropic.checked qq13 qq38 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ qq668 :) :); have qq670 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq13 qq38 9 qq23 37 rfl rfl) qq669 :); have qq675 := (fun
     (qq11 : ¬Tropic.Promo qq13 true qq15 qq17) => have qq671 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq11 :); have qq672 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 9))) qq670 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))) qq671 :); have qq673 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 10)) qq506 _ qq672 :); (Tropic.Lin.finish qq13 qq38 true qq15 true
     (Tropic.Pack.spot (Nat.pow 37 3)) (@Tropic.spot_intro qq13 _ 3 qq15 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 4))
     (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0)))))) (Tropic.Lin.plus _ _ _ _ _ qq501 _ qq673) 0 (@Tropic.checked qq13 qq38 _ 37 rfl rfl) qq467 :) :);
     have qq676 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq675) :); have qq677 := (Tropic.Step.cmp_link _ qq47 _ _ qq676 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) :); have qq679 := (Tropic.Mag.strong _ _ qq24 _ _ _
     (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 2 qq9 37 rfl rfl) qq127 qq69 :); have qq680 := (Tropic.Mag.plus _ _ _ _ qq679 _ (@Tropic.Mag.plus qq13 qq38 qq24 _ qq496 _
     (@Tropic.Mag.weak qq13 qq38 qq24 qq47 qq15 _ (Tropic.spot_intro qq13 qq38 3 qq15 37 rfl rfl) qq17 _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) qq676 (Tropic.Step.cmp_link _ qq47 _ _ qq123 qq56) (Tropic.Mag.twoMark qq13 qq24))) :);
     have qq682 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq13 qq38 0 qq17 37 rfl rfl) _ _ (Tropic.spot_intro qq13 qq38 1 qq18 37 rfl rfl) qq678 qq677 _ qq680 qq681 :); (Tropic.Mag.finish _ _ qq682 :)
   exact Classical.byContradiction qq683)

end Plates
end OAI.NumberTheory.RankCircuits.Square
