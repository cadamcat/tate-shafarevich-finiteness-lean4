-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Lag
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Merge
public import OAI.NumberTheory.EllipticRank.Low.Curtain

/-!
# Cooling mesh row prices

As OAI.NumberTheory.EllipticRank.Low.Cast for MM. We transfer the whole finite tuple
using portal products. Its high kernel is in compiling budget up to a
standard overrun by merging single-column relations, so pay with lag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Square Square.SaleRow

namespace Portal
variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X Y : C.Obj} {x y : D.Obj} {t : Tune G L}

def bank (a : Portal t X x) : ∀ n, Portal t (tuple n X) (tuple n x)
  | 0 => a
  | n+1 => a.prod (bank a n)

theorem bank_stripe {a : Portal t X x} {b : Portal t Y y} {n}
    {F : Fin (n+1) → (X ⟶ₕ Y)} {f : Fin (n+1) → (x ⟶ₕ y)}
    (h : ∀ i, a.Maps b (F i) (f i)) :
    (a.bank n).Maps b (stripe F) (stripe f) := by
  induction n with
  | zero => exact h 0
  | succ _ ih => exact (h 0).copair (ih (fun i => h i.succ))

end Portal

namespace Booth

/-- Portal between bands coming from the lamp. -/
inductive Shines (b : Booth) :
    {X : b.Q.C.Obj} → {x : b.C.Obj} → Portal b.tune X x → Prop
  | mk {w : b.W} {X : Band b.Q.C (Cable.core w)} {x : Band b.C w}
      (i : b.pale.Lit X x) : Shines b i.gate

variable {b : Booth} {X Y : b.Q.C.Obj} {x y : b.C.Obj}
  {p : Portal b.tune X x} {q : Portal b.tune Y y}

theorem Shines.prod (h : b.Shines p) (k : b.Shines q) : b.Shines (p.prod q) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := k
  exact (i.gate_prod j).symm ▸ Shines.mk (i.prod j)

theorem Shines.bank (h : b.Shines p) : (n : ℕ) → b.Shines (p.bank n)
  | 0 => h
  | n+1 => h.prod (h.bank n)

theorem Shines.beat (h : b.Shines p) {S : X.Sub} {s : x.Sub}
    (hs : p.Matches S s) {n} (k : b.soon n S.zone) :
    (b.gauge.ht s.zone).val ≤ₐ[b.L.v] (b.Q.ht S.zone / b.s.unit).val := by
  obtain ⟨i⟩ := h
  exact b.beat_soon k (i.test.mp hs)

end Booth

namespace Ask
variable {z : Plates false} {r : Scope z.toParams} (a : Ask z r)
variable {n : ℕ}

theorem shines (x) : a.b.Shines (a.performance.V x) :=
  .mk (a.pale x)

theorem mm_soon (s x y A) : a.b.soon 0 (z.MM s x y A) := by
  rw [Booth.soon,Nat.cast_zero,mul_zero,add_zero]
  exact a.funds.mm s x y A

theorem mmn_soon (s x y) (A : Fin (n+1) → z.branch) (hy : (z.ev s y).Surjective) :
    a.b.soon n (z.MMN s x y A) := by
  induction n with
  | zero =>
    rw [z.MMN_zero A]
    exact a.mm_soon ..
  | succ _ ih =>
    rw [z.MMN_succ hy A]
    exact a.b.soon_image_prod (a.mm_soon ..) (ih _) _

theorem ht_MMN (s x y) (A : Fin (n+1) → z.branch) (hy : (z.ev s y).Surjective) :
    (a.kit.out.height (a.kit.out.MMN s x y A)).val ≤ₐ[r.L.v]
      (z.height (z.MMN s x y A) / z.unit).val := by
  have p : (((a.performance.V x).bank n).prod (a.performance.V y)).Maps
      (a.performance.V s.mu) (z.rowN s x y A) (a.kit.out.rowN s x y A) := by
    unfold Plates.rowN
    refine (Portal.bank_stripe ?_).copair (a.performance.ev s y)
    exact fun i => ((a.performance.br s (A i)).comp (a.performance.ev s x)).neg
  exact (((a.shines x).bank n).prod (a.shines y)).beat p.ker (a.mmn_soon _ _ _ _ hy)

open ScaleSeq

theorem meshSaleN (q : QuoteSheet) (quoted : z.Quoted q) (h : MeshSaleN z n q)
    (e : r.L = SlackS 600000000) :
    MeshSaleN a.win.b.out n q := by
  let := a.pages
  intro j c hx hy A hA
  rw [a.win.render.one,div_one]
  change (a.kit.out.height (a.kit.out.MMN c.s c.x c.y A)).val ≤ₐ[Slack 600000000] z.limit c
  have H := h j hx hy A hA
  change z.Wide c.y at hy
  have hs : z.Live c.s := (quoted j).1
  have K := a.ht_MMN c.s c.x c.y A (z.ev_surj hs hy.width (by (set_option backward.isDefEq.respectTransparency false in
                                                               let qq2 := z.toParams
                                                               let qq3 := qq2.toSettings
                                                               let qq4 := Scale.v qq3.G
                                                               have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let qq7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
                                                               let qq8 := Tropic.Step.two qq7
                                                               let qq9 := Params.floorWide qq2
                                                               let qq10 := Tropic.Step.one qq7
                                                               let qq11 := Tropic.Op.sub qq7 qq9 qq10
                                                               let qq12 := Slot.mu (Quote.s c) - Quote.y c
                                                               let qq13 := max qq12 0
                                                               let qq14 := Slot.t (Quote.s c)
                                                               have qq15 := Tropic.Op.subRow qq7 (qq14 * Slot.ell (Quote.s c)) (Quote.y c)
                                                               let qq16 := Tropic.Step.zero qq7
                                                               let qq17 := HB.ell (Slot.I (Quote.s c))
                                                               let qq18 := Tropic.Op.sub qq7 qq10 qq17
                                                               let qq19 := Params.slotCap qq2
                                                               have qq20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               let qq21 : (Tropic.Basis qq7) := { base := 23, env := Tropic.fork qq7 10 (Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => Tropic.Op.sub qq7 qq13 qq16) fun h =>
                                                                                                    qq16) (Tropic.fork qq7 2 (fun h => qq13) (Tropic.fork qq7 3 (fun h => qq12) fun h => Quote.y c))) (Tropic.fork qq7 7 (Tropic.fork qq7 5
                                                                                                    (fun h => qq14 * Slot.ell (Quote.s c)) (Tropic.fork qq7 6 (fun h => Tropic.Op.sub qq7 qq13 qq12) fun h => Tropic.Op.sub qq7 qq9
                                                                                                    (Quote.y c))) (Tropic.fork qq7 8 (fun h => qq9) (Tropic.fork qq7 9 (fun h => qq18) fun h => qq17)))) (Tropic.fork qq7 15 (Tropic.fork qq7 12
                                                                 (Tropic.fork qq7 11 (fun h => qq10) fun h => qq11) (Tropic.fork qq7 13 (fun h => Tropic.Op.sub qq7 qq14 qq19) (Tropic.fork qq7 14 (fun h => qq19) fun h => qq14)))
                                                                 (Tropic.fork qq7 18 (Tropic.fork qq7 16 (fun h => Tropic.Step.cost qq7 qq19) (Tropic.fork qq7 17 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => 2))
                                                                 (Tropic.fork qq7 19 (fun h => Tropic.Op.sub qq7 (Scale.v ⊥) 2) (Tropic.fork qq7 20 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v
                                                                 (Scale.of 2 Scale.instBot._proof_1)))))) }
                                                               have qq22 := Tropic.spot_intro qq7 qq21 4 (Quote.y c) 23 rfl rfl
                                                               have qq23 := Tropic.spot_intro qq7 qq21 5 (qq14 * Slot.ell (Quote.s c)) 23 rfl rfl
                                                               have qq24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq21 3 qq12 23 rfl rfl) _ _ qq22 _ _ qq23 qq15
                                                               have qq25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq7 qq21 6 _ 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq21 3 qq12 23 rfl rfl) _ _
                                                                 (Tropic.spot_intro qq7 qq21 2 qq13 23 rfl rfl) (Tropic.Op.subRow qq7 qq13 qq12)
                                                               have qq26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq24) _ qq25
                                                               have qq27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq21 _ (@Tropic.Lin.radd qq7 qq21 qq18 _ (@Tropic.spot_intro qq7 qq21 9 qq18 23 rfl rfl) qq17 _
                                                                 (@Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) qq10 _ (@Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) (@Tropic.Op.subRow qq7 qq10 qq17))) _ (@Tropic.Lin.rzNeg qq7 qq21 _
                                                                 (@Tropic.Lin.radd qq7 qq21 qq11 _ (@Tropic.spot_intro qq7 qq21 12 qq11 23 rfl rfl) qq10 _ (@Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) qq9 _
                                                                 (@Tropic.spot_intro qq7 qq21 8 qq9 23 rfl rfl) (@Tropic.Op.subRow qq7 qq9 qq10)))
                                                               have qq28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq21 _ _ (@Tropic.spot_intro qq7 qq21 7 _ 23 rfl rfl) _ _ qq22 qq9 _ (@Tropic.spot_intro qq7 qq21 8 qq9 23 rfl rfl)
                                                                 (@Tropic.Op.subRow qq7 qq9 _)) _ qq27
                                                               have qq29 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq26 _ qq28)
                                                               have qq32 := fun (qq30 : ¬Tropic.Good qq7 true false qq17) => @Iff.mp (0 < qq17) (¬Tropic.Good qq7 true true qq17) (Tropic.Op.ltNot qq7 qq16 qq17) (HB.ell_pos (Slot.I
                                                                 (Quote.s c))) (Tropic.Step.sign_cover _ _ qq30)
                                                               have qq33 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) (Classical.byContradiction qq32)
                                                               have qq35 := @Iff.mp _ (¬Tropic.Cmp qq7 qq19 qq9 qq10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                               let qq36 := (KitParts.out (win a).b).toSettings
                                                               have qq37 := @Iff.mp _ (¬Tropic.Cmp qq7 qq8 (Scale.v qq36.G) qq10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                               have qq38 := Tropic.Step.cmp_link qq7 (Scale.v qq3.sharp) (Scale.v qq36.G) qq10 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ qq37)
                                                               have qq41 := fun (qq39 : Tropic.Good qq7 false false qq14) => @Iff.mp (0 < qq14) (¬Tropic.Good qq7 true true qq14) (Tropic.Op.ltNot qq7 qq16 qq14) (Slot.t_pos (Quote.s c))
                                                                 (Tropic.Step.of_zero qq7 qq14 true qq39)
                                                               have qq44 := fun (qq42 : Tropic.Good qq7 false false qq17) => @Iff.mp (0 < qq17) (¬Tropic.Good qq7 true true qq17) (Tropic.Op.ltNot qq7 qq16 qq17) (HB.ell_pos (Slot.I
                                                                 (Quote.s c))) (Tropic.Step.of_zero qq7 qq17 true qq42)
                                                               have qq45 := Tropic.Step.prod_nz qq7 qq14 qq17 (qq14 * Slot.ell (Quote.s c)) rfl qq41 qq44
                                                               have qq46 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq21 15 qq14 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) _ _ qq23 rfl qq45
                                                               have qq47 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq7 qq21 16 _ 23 rfl rfl) (Tropic.Mag.rootMark qq7 qq19)
                                                               have qq48 := Tropic.Mag.ofUnit _ _ qq19 _ qq46
                                                               have qq49 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v qq36.u) qq19 qq10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap qq2)))
                                                               have qq50 := Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq21 14 qq19 23 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq21 16 _ 23 rfl rfl) (Tropic.Step.cost_lb qq7 qq19)
                                                                 (Tropic.Step.cmp_z _ _ _ _ qq49) (Tropic.Mag.twoMark qq7 qq19)
                                                               have qq51 := Tropic.spot_intro qq7 qq21 17 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                                               have qq53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq7 qq21 18 2 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) _ _ (Tropic.Op.castRow qq7 2)
                                                               have qq54 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq7 qq21 _ (@Tropic.Lin.radd qq7 qq21 qq18 _ (@Tropic.spot_intro qq7 qq21 9 qq18 23 rfl rfl) qq17 _
                                                                 (Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) (@Tropic.Op.subRow qq7 qq10 qq17))) 2
                                                               have qq55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq21 _ (@Tropic.Lin.radd qq7 qq21 _ _ (@Tropic.spot_intro qq7 qq21 19 _ 23 rfl rfl) _ _
                                                                 (Tropic.spot_intro qq7 qq21 18 2 23 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq21 20 _ 23 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ (@Tropic.Lin.radd qq7 qq21 _ _
                                                                 (@Tropic.spot_intro qq7 qq21 21 _ 23 rfl rfl) _ _ qq51 _ _ (@Tropic.spot_intro qq7 qq21 20 _ 23 rfl rfl) (@Tropic.Op.subRow qq7 _ _))
                                                               have qq56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq53 _ qq54) _ qq55
                                                               have qq59 := fun (qq57 : ¬Tropic.Good qq7 true false qq18) => @Iff.mp (qq17 < 1) _ (Tropic.Op.ltNot qq7 qq17 qq10) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _
                                                                 (@Tropic.Op.leSub qq7 qq10 qq17) (@Tropic.Step.sign_cover qq7 qq18 qq57))
                                                               have qq60 := Tropic.Lin.ofGood _ _ _ qq17 _ _ _ (Tropic.spot_intro qq7 qq21 9 qq18 23 rfl rfl) (Classical.byContradiction qq59)
                                                               have qq61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) qq60 2
                                                               have qq62 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq17 _ qq56) _ qq61
                                                               have qq63 := Tropic.spot_intro qq7 qq21 19 (Tropic.Op.sub qq7 (Scale.v ⊥) 2) 23 rfl rfl
                                                               have qq64 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 _ _) Scale.v_bot)
                                                               have qq65 := Tropic.spot_intro qq7 qq21 21 (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                                               have qq66 := Tropic.Op.eqSub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                               have qq67 := @Iff.mp _ (Tropic.Good qq7 false false (Tropic.Op.sub qq7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) qq66 rfl
                                                               have qq68 := Tropic.Lin.ofGood _ _ _ qq17 _ _ _ qq65 (Tropic.Step.of_zero _ _ true qq67)
                                                               have qq72 := fun (qq52 : ¬Tropic.Promo qq7 true qq17 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have qq69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 23 17))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq51 qq52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) qq68 :); have qq70 := (Tropic.Lin.plus _ _ _ _
                                                                 (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Lin.ofGood _ _ _ qq17 _ _ _ qq63 qq64) _ qq69 :);
                                                                 (Tropic.Lin.finish qq7 qq21 true qq17 true (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                    (Nat.pow 23 11)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19))
                                                                    (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21))
                                                                    (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)) (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))))
                                                                    (Tropic.Lin.plus _ _ _ _ _ qq62 _ qq70) 1 (@Tropic.checked qq7 qq21 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq16 qq17) (HB.ell_pos (Slot.I (Quote.s c)))) :)
                                                               have qq73 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq72)
                                                               have qq74 := Tropic.Mag.weak _ _ _ qq8 _ _ qq51 _ _ (Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                                 (Tropic.Step.cmp_link _ qq8 _ _ qq73 qq44) (Tropic.Mag.twoMark qq7 qq19)
                                                               have qq75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq48 _ qq47) _ (Tropic.Mag.plus _ _ _ _ qq50 _ qq74)
                                                               have qq76 := Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) _ _ qq51 qq73 qq44 (Tropic.Mag.twoMark qq7 qq19)
                                                               have qq81 := fun (qq78 : Tropic.Cmp qq7 qq8 qq9 qq17) => have qq79 := (Tropic.Mag.plus _ _ _ _ qq74 _ (@Tropic.Mag.plus qq7 qq21 qq19 _ qq76 _
                                                                 (@Tropic.Mag.weak qq7 qq21 qq19 qq8 qq9 _ (Tropic.spot_intro qq7 qq21 8 qq9 23 rfl rfl) qq17 _ (Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) qq78
                                                                 (@Tropic.Step.cmp_z qq7 qq19 qq9 qq10 qq35) (Tropic.Mag.twoMark qq7 qq19))) :); have qq80 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq21 8 qq9 23 rfl rfl) qq35 qq38 _ qq79 (@Tropic.checked qq7 qq21 _ 23 rfl rfl) :);
                                                                 (Tropic.Mag.finish _ _ qq80 :)
                                                               have qq82 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) qq81
                                                               have qq83 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq21 _ qq9 _ qq27) (Tropic.Pack.spot (Nat.pow 23 10)) qq82
                                                               have qq86 := Tropic.Lin.ofZero _ _ true qq18 _ (@Tropic.Lin.rzNeg qq7 qq21 _ (@Tropic.Lin.radd qq7 qq21 qq18 _ (Tropic.spot_intro qq7 qq21 9 qq18 23 rfl rfl) qq17 _
                                                                 (Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) qq10 _ (Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) (@Tropic.Op.subRow qq7 qq10 qq17)))
                                                               have qq88 := Tropic.Lin.ofGood _ _ _ qq18 _ _ _ (Tropic.spot_intro qq7 qq21 10 qq17 23 rfl rfl) (Classical.byContradiction qq32)
                                                               have qq92 := fun (qq90 : Tropic.Good qq7 true true qq18) => @Iff.mp (qq17 < 1) _ (Tropic.Op.ltNot qq7 qq17 qq10) (Slot.ell_lt (Quote.s c)) (@Iff.mpr _ _
                                                                 (@Tropic.Op.leSub qq7 qq10 qq17) qq90)
                                                               have qq94 := fun (qq85 : ¬Tropic.Cmp qq7 qq8 qq18 qq10) => have qq87 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) qq85 :);
                                                                 have qq89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) qq87 (Tropic.Pack.spot (Nat.pow 23 10)) qq88 :);
                                                                 (Tropic.Lin.finish qq7 qq21 true qq18 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro qq7 qq21 9 qq18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ qq86 _ qq89) 0
                                                                    (@Tropic.checked qq7 qq21 _ 23 rfl rfl) qq92 :)
                                                               have qq98 := fun (qq95 : Tropic.Good qq7 false false qq18) => have qq96 := (@Iff.mpr _ (Tropic.Good qq7 true true qq18) (Tropic.Op.leSub qq7 qq10 qq17)
                                                                 (Tropic.Step.of_zero _ _ true qq95) :); (@Iff.mp (qq17 < 1) _ (Tropic.Op.ltNot qq7 qq17 qq10) (Slot.ell_lt (Quote.s c)) qq96 :)
                                                               have qq99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq21 9 qq18 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) (Classical.byContradiction qq94) qq98
                                                                 (Tropic.Mag.twoMark qq7 qq19)
                                                               have qq102 := fun (qq84 : Tropic.Cmp qq7 qq8 qq9 qq18) => have qq100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq21 8 qq9 23 rfl rfl) _ _
                                                                 (Tropic.spot_intro qq7 qq21 9 qq18 23 rfl rfl) qq84 (Tropic.Step.cmp_z _ _ _ _ qq35) (Tropic.Mag.twoMark qq7 qq19) :); have qq101 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq21 8 qq9 23 rfl rfl) qq35 qq38 _ (Tropic.Mag.plus _ _ _ _ qq99 _ qq100)
                                                                 (@Tropic.checked qq7 qq21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq101 :)
                                                               have qq103 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq21 9 qq18 23 rfl rfl) qq102
                                                               have qq107 := fun (qq77 : ¬Tropic.Cmp qq7 qq8 qq9 qq11) => have qq104 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq7 qq21 12 qq11 23 rfl rfl) qq77 :);
                                                                 have qq105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) qq103 (Tropic.Pack.spot (Nat.pow 23 12)) qq104 :);
                                                                 (Tropic.Lin.finish qq7 qq21 false qq9 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro qq7 qq21 8 qq9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                                                                    (Nat.pow 23 12)))) (Tropic.Lin.plus _ _ _ _ _ qq83 _ qq105) 0 (@Tropic.checked qq7 qq21 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ qq35) :)
                                                               have qq108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq21 8 qq9 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq21 12 qq11 23 rfl rfl) (Classical.byContradiction qq107)
                                                                 (Tropic.Step.cmp_z _ _ _ _ qq35) (Tropic.Mag.twoMark qq7 qq19)
                                                               have qq112 := fun (qq109 : Tropic.Good qq7 false false qq11) => have qq110 := (@Iff.mpr _ (Tropic.Good qq7 true true qq11) (Tropic.Op.leSub qq7 qq9 qq10)
                                                                 (Tropic.Step.of_zero _ _ true qq109) :); (@Iff.mp (1 < qq9) _ (Tropic.Op.ltNot qq7 qq10 qq9) (And.left (Params.gaps_floorWide qq2)) qq110 :)
                                                               have qq116 := Tropic.spot_intro qq7 qq21 13 (Tropic.Op.sub qq7 qq14 qq19) 23 rfl rfl
                                                               have qq117 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq14 qq19)) (Tropic.Op.leSub qq7 qq14 qq19) (@And.right _ _ (@And.right _ _ hs))
                                                               have qq121 := fun (qq114 : ¬Tropic.Promo qq7 true qq14 qq19) => have qq115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq21 14 qq19 23 rfl rfl) qq114 :);
                                                                 have qq118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) qq115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))
                                                                 (Tropic.Lin.ofGood _ _ _ qq14 _ _ _ qq116 qq117) :); have qq119 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq21 _ qq14 _ (@Tropic.Lin.radd qq7 qq21 _ _
                                                                 (@Tropic.spot_intro qq7 qq21 13 _ 23 rfl rfl) qq19 _ (Tropic.spot_intro qq7 qq21 14 qq19 23 rfl rfl) qq14 _ (Tropic.spot_intro qq7 qq21 15 qq14 23 rfl rfl)
                                                                 (@Tropic.Op.subRow qq7 qq14 qq19))) _ qq118 :); (Tropic.Lin.finish qq7 qq21 true qq14 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro qq7 qq21 15 qq14 23 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14)))
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                    (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) qq119 0 (@Tropic.checked qq7 qq21 _ 23 rfl rfl)
                                                                                                                    (@Iff.mp _ _ (Tropic.Op.ltNot qq7 qq16 qq14) (Slot.t_pos (Quote.s c))) :)
                                                               have qq122 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq121)
                                                               have qq123 := Tropic.Mag.weak _ _ _ qq8 _ _ (Tropic.spot_intro qq7 qq21 15 qq14 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq21 14 qq19 23 rfl rfl) qq122 qq41
                                                                 (Tropic.Mag.twoMark qq7 qq19)
                                                               have qq126 := fun (qq34 : Tropic.Cmp qq7 qq8 qq11 (qq14 * Slot.ell (Quote.s c))) => have qq113 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro qq7 qq21 12 qq11 23 rfl rfl) _ _ qq23 qq34 qq112 (Tropic.Mag.twoMark qq7 qq19) :); have qq124 := (Tropic.Mag.plus _ _ _ _
                                                                 (Tropic.Mag.plus _ _ _ _ qq76 _ qq108) _ (Tropic.Mag.plus _ _ _ _ qq113 _ qq123) :); have qq125 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro qq7 qq21 11 qq10 23 rfl rfl) _ _ (Tropic.spot_intro qq7 qq21 8 qq9 23 rfl rfl) qq35 qq38 _ (Tropic.Mag.plus _ _ _ _ qq75 _ qq124)
                                                                 (@Tropic.checked qq7 qq21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ qq125 :)
                                                               have qq127 := Tropic.Lin.ofSmall _ _ true _ true _ _ qq23 qq126
                                                               have qq128 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) qq33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) qq127
                                                               have qq131 := Tropic.Lin.ofZero _ _ true qq13 _ (@Tropic.Lin.rzNeg qq7 qq21 _ (@Tropic.Lin.radd qq7 qq21 _ _ (@Tropic.spot_intro qq7 qq21 0 _ 23 rfl rfl) qq16 _
                                                                 (@Tropic.spot_intro qq7 qq21 1 qq16 23 rfl rfl) qq13 _ (Tropic.spot_intro qq7 qq21 2 qq13 23 rfl rfl) (@Tropic.Op.subRow qq7 qq13 qq16)))
                                                               have qq132 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq16)
                                                               have qq133 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq7 qq21 1 qq16 23 rfl rfl) qq132
                                                               have qq134 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (@Tropic.spot_intro qq7 qq21 0 _ 23 rfl rfl) (Tropic.Op.maxY qq7 qq12 qq16)
                                                               have qq135 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) qq133 (Tropic.Pack.spot (Nat.pow 23 0)) qq134
                                                               have qq137 := fun (qq130 : ¬Tropic.Good qq7 true false qq13) => Tropic.Lin.finish qq7 qq21 true qq13 false (Tropic.Pack.spot (Nat.pow 23 2))
                                                                 (Tropic.spot_intro qq7 qq21 2 qq13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                                                 (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ qq131 _ qq135) 0 (@Tropic.checked qq7 qq21 _ 23 rfl rfl) qq130
                                                               have qq139 := fun (qq129 : Tropic.Promo qq7 false qq11 qq13) => Tropic.Step.promo_sign _ _ _ _ qq129 (Classical.byContradiction qq137)
                                                               have qq140 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq21 2 qq13 23 rfl rfl) qq139
                                                               have qq143 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq7 qq21 9 qq18 23 rfl rfl) (Classical.byContradiction qq59)
                                                               have qq144 := Tropic.spot_intro qq7 qq21 7 (Tropic.Op.sub qq7 qq9 (Quote.y c)) 23 rfl rfl
                                                               have qq145 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq9 (Quote.y c))) (Tropic.Op.leSub qq7 qq9 (Quote.y c)) (@And.right _ _ hy)
                                                               have qq146 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ qq144 qq145) (Tropic.Pack.spot
                                                                 (Nat.pow 23 9)) qq143
                                                               have qq150 := fun (qq148 : Tropic.Good qq7 true true qq11) => @Iff.mp (1 < qq9) _ (Tropic.Op.ltNot qq7 qq10 qq9) (And.left (Params.gaps_floorWide qq2)) (@Iff.mpr _ _
                                                                 (Tropic.Op.leSub qq7 qq9 qq10) qq148)
                                                               have qq152 := fun (qq5 : ¬Tropic.Cmp qq7 qq8 qq11 (Tropic.Op.sub qq7 qq13 qq12)) => have qq141 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                 (@Tropic.spot_intro qq7 qq21 6 _ 23 rfl rfl) qq5 :); have qq142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) qq140 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 23 6))) qq141 :); have qq147 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq128) _ (Tropic.Lin.plus _ _ _ _ _ qq142 _ qq146) :);
                                                                 (Tropic.Lin.finish qq7 qq21 true qq11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro qq7 _ 12 qq11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                                                                    (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                    (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.spot (Nat.pow 23 9))))) qq147 0
                                                                    (@Tropic.checked qq7 qq21 _ 23 rfl rfl) qq150 :)
                                                               have qq153 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq152) qq112
                                                               have qq154 := Tropic.Step.of_zero _ (Tropic.Op.sub qq7 qq13 qq16) true (Tropic.Op.maxComp qq7 qq12 qq16 qq153)
                                                               have qq155 := Tropic.spot_intro qq7 qq21 0 (Tropic.Op.sub qq7 qq13 qq16) 23 rfl rfl
                                                               have qq156 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq16)
                                                               have qq157 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq7 qq21 1 qq16 23 rfl rfl) qq156
                                                               have qq158 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) qq157 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
                                                                 (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq155 qq154)
                                                               have qq159 := Tropic.Lin.ofZero _ _ true qq13 _ (@Tropic.Lin.radd qq7 qq21 _ _ qq155 qq16 _ (Tropic.spot_intro qq7 qq21 1 qq16 23 rfl rfl) qq13 _
                                                                 (Tropic.spot_intro qq7 qq21 2 qq13 23 rfl rfl) (@Tropic.Op.subRow qq7 qq13 qq16))
                                                               have qq167 := fun (qq1 : ¬AlmostLE qq4 (Slot.mu (Quote.s c)) (Quote.y c)) => have qq162 := (fun (qq161 : ¬Tropic.Cmp qq7 qq4 qq10 qq13) => qq1 (@Iff.mpr _ _
                                                                 (@Iff.refl _) qq161) :); have qq165 := (fun (qq160 : Tropic.Good qq7 true true qq13) => have qq163 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction qq137) qq160 :);
                                                                 (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq162) qq38 qq163 :) :);
                                                                 (Tropic.Lin.finish qq7 qq21 true qq13 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                    (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ qq159 _ qq158) 0
                                                                    (@Tropic.checked qq7 qq21 _ 23 rfl rfl) qq165 :)
                                                               exact Classical.byContradiction qq167)))
  rw [e] at K
  subst c
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Slack 600000000
   let qq3 := z.toChassis
   let qq4 := ieval q.ask j
   let qq5 := Scale.R.val (Chassis.height (KitParts.out (kit a)).toChassis (Plates.MMN (KitParts.out (kit a)) (Quote.s qq4) (Quote.x qq4) (Quote.y qq4) A))
   let qq6 := Params.limit qq3.toParams qq4
   have qq8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq8 }
   let qq10 := qq5 - qq6
   let qq11 := max qq10 0
   let qq12 := Tropic.Step.zero qq9
   let qq13 := Tropic.Op.sub qq9 qq11 qq12
   let qq14 := Scale.R.val (Chassis.height qq3 (Plates.MMN z (Quote.s qq4) (Quote.x qq4) (Quote.y qq4) A) / Chassis.unit qq3)
   let qq15 := Tropic.Step.one qq9
   let qq16 : (Tropic.Basis qq9) := { base := 29, env := Tropic.fork qq9 7 (Tropic.fork qq9 3 (Tropic.fork qq9 1 (Tropic.fork qq9 0 (fun h => max (qq14 - qq6) 0) fun h => qq15) (Tropic.fork qq9 2 (fun h => qq11) fun h => qq13))
                                        (Tropic.fork qq9 5 (Tropic.fork qq9 4 (fun h => qq10) fun h => qq6) (Tropic.fork qq9 6 (fun h => qq5) fun h => Tropic.Op.sub qq9 qq11 qq10))) (Tropic.fork qq9 11 (Tropic.fork qq9 9 (Tropic.fork qq9 8
     (fun h => qq12) fun h => qq5 - qq14) (Tropic.fork qq9 10 (fun h => qq14) fun h => Tropic.Op.sub qq9 (max (qq5 - qq14) 0) (qq5 - qq14))) (Tropic.fork qq9 13 (Tropic.fork qq9 12 (fun h => max (qq5 - qq14) 0) fun h => qq14 - qq6)
     (Tropic.fork qq9 14 (fun h => Tropic.Op.sub qq9 (max (qq14 - qq6) 0) (qq14 - qq6)) (Tropic.fork qq9 15 (fun h => Tropic.Step.cost qq9 qq2) fun h => qq2)))) }
   have qq17 := Tropic.spot_intro qq9 qq16 7 (Tropic.Op.sub qq9 qq11 qq10) 29 rfl rfl
   have qq18 := Tropic.Lin.radd _ _ _ _ qq17 _ _ (Tropic.spot_intro qq9 qq16 4 qq10 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Op.subRow qq9 qq11 qq10)
   have qq19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 8 qq12 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Op.subRow qq9 qq11 qq12)
   have qq20 := Tropic.Lin.rzPlus _ _ _ qq18 _ (Tropic.Lin.rzNeg _ _ _ qq19)
   have qq21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq9 _ _ (@Tropic.Lin.radd qq9 _ qq10 _ (@Tropic.spot_intro qq9 _ 4 qq10 29 rfl rfl) qq6 _ (@Tropic.spot_intro qq9 _ 5 qq6 29 rfl rfl) qq5 _
     (@Tropic.spot_intro qq9 _ 6 qq5 29 rfl rfl) (@Tropic.Op.subRow qq9 qq5 qq6))) _ qq20
   have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq9 qq16 _ _ (@Tropic.spot_intro qq9 qq16 9 _ 29 rfl rfl) qq14 _ (@Tropic.spot_intro qq9 qq16 10 qq14 29 rfl rfl) qq5 _ (@Tropic.spot_intro qq9 qq16 6 qq5 29 rfl rfl)
     (@Tropic.Op.subRow qq9 qq5 qq14)) _ (@Tropic.Lin.rzNeg qq9 qq16 _ (@Tropic.Lin.radd qq9 qq16 _ _ (@Tropic.spot_intro qq9 qq16 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq16 9 _ 29 rfl rfl) _ _
     (@Tropic.spot_intro qq9 qq16 12 _ 29 rfl rfl) (@Tropic.Op.subRow qq9 _ _)))
   have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq9 qq16 _ _ (@Tropic.spot_intro qq9 qq16 13 _ 29 rfl rfl) qq6 _ (@Tropic.spot_intro qq9 qq16 5 qq6 29 rfl rfl) qq14 _ (@Tropic.spot_intro qq9 qq16 10 qq14 29 rfl rfl)
     (@Tropic.Op.subRow qq9 qq14 qq6)) _ (@Tropic.Lin.rzNeg qq9 qq16 _ (@Tropic.Lin.radd qq9 qq16 _ _ (@Tropic.spot_intro qq9 qq16 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq16 13 _ 29 rfl rfl) _ _
     (@Tropic.spot_intro qq9 qq16 0 _ 29 rfl rfl) (@Tropic.Op.subRow qq9 _ _)))
   have qq24 := Tropic.Lin.rzPlus _ _ _ qq21 _ (Tropic.Lin.rzPlus _ _ _ qq22 _ qq23)
   have qq25 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq12)
   have qq26 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq9 qq16 8 qq12 29 rfl rfl) qq25
   have qq28 := Tropic.Lin.ofGood _ _ false qq11 false _ _ (Tropic.spot_intro qq9 qq16 8 qq12 29 rfl rfl) rfl
   have qq34 := @Iff.mp _ (¬Tropic.Cmp qq9 (Scale.v (KitParts.out (kit a)).h) (Scale.v qq3.G) qq15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
   have qq35 := Tropic.Step.cmp_link qq9 (Scale.v (KitParts.out (kit a)).sharp) (Scale.v qq3.G) qq15 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ qq34)
   let qq46 := Tropic.Step.two qq9
   have qq48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl)
   have qq49 := Tropic.Mag.ofUnit _ _ (Scale.v (SlackS 600000000)) _ (Tropic.Mag.negUnit _ _ _ qq48)
   have qq51 := @Iff.mp _ (¬Tropic.Cmp qq9 (Q 509999999) qq2 qq15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have qq52 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ qq48)
   have qq55 := fun (qq53 : Tropic.Good qq9 false false qq2) => @Iff.mp (0 < qq2) (¬Tropic.Good qq9 true true qq2) (Tropic.Op.ltNot qq9 qq12 qq2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero qq9 qq2 true qq53)
   have qq56 := Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.cost_lb qq9 qq2) qq55
   have qq61 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ qq48
   have qq63 := fun (qq50 : Tropic.Cmp qq9 qq46 (Tropic.Step.cost qq9 qq2) qq15) => have qq57 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) qq50 qq56
     (Tropic.Mag.twoMark qq9 (Q 509999999)) :); have qq58 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq52 _ qq57) (@Tropic.checked qq9 qq16 _ 29 rfl rfl) :);
     have qq59 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) qq58 :); have qq60 := (Tropic.Mag.plus _ _ _ _ qq59 _ (@Tropic.Mag.weak qq9 qq16 _ qq46 qq2 _ (Tropic.spot_intro qq9 qq16 16 qq2 29 rfl rfl) _ _
     (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) (Tropic.Step.cost_lb qq9 qq2) qq55 (Tropic.Mag.twoMark qq9 (Q 509999999))) :); have qq62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) _ _
     (Tropic.spot_intro qq9 qq16 16 qq2 29 rfl rfl) qq51 qq35 _ (Tropic.Mag.plus _ _ _ _ qq61 _ qq60) (@Tropic.checked qq9 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq62 :)
   have qq64 := Tropic.Mag.twoMark qq9 (Scale.v (SlackS 600000000))
   have qq65 := Tropic.Mag.weak _ _ _ qq46 _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 16 qq2 29 rfl rfl) (Tropic.Step.cost_ub _ _ qq63) qq56 qq64
   have qq66 := Tropic.Mag.rootMark qq9 (Scale.v (SlackS 600000000))
   have qq67 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq16 16 qq2 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) qq55 qq66
   have qq68 := Tropic.Mag.plus _ _ _ _ qq49 _ (Tropic.Mag.plus _ _ _ _ qq65 _ qq67)
   have qq69 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) _ qq68 (@Tropic.checked qq9 qq16 _ 29 rfl rfl)
   have qq75 := Tropic.checked qq9 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have qq83 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (@Tropic.spot_intro qq9 qq16 11 _ 29 rfl rfl) (@Tropic.Op.maxX qq9 _ qq12)
   have qq86 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (@Tropic.spot_intro qq9 qq16 14 _ 29 rfl rfl) (@Tropic.Op.maxX qq9 _ qq12)
   have qq101 := Tropic.spot_intro qq9 qq16 0 (max (qq14 - qq6) 0) 29 rfl rfl
   have qq102 := @Iff.mp _ (¬Tropic.Cmp qq9 qq2 qq15 (max (qq14 - qq6) 0)) (@Iff.refl _) H
   have qq103 := Tropic.checked qq9 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) 29 rfl rfl
   have qq105 := fun (qq1 : ¬AlmostLE qq2 qq5 qq6) => have qq33 := (fun (qq32 : ¬Tropic.Cmp qq9 qq2 qq15 qq11) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq32) :); have qq36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq33) qq35 :);
     have qq38 := (fun (qq27 : ¬Tropic.Good qq9 false false (Tropic.Op.sub qq9 qq11 qq10)) => have qq29 := (Tropic.Lin.ofGood _ _ false qq11 false _ _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) (Tropic.Op.maxComp qq9 qq10 qq12 qq27) :);
     have qq30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) qq28 (Tropic.Pack.spot (Nat.pow 29 3)) qq29 :); have qq31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq9 qq16 _ qq11 _
     (Tropic.Lin.rzNeg _ _ _ qq19)) _ qq30 :); (Tropic.Lin.finish qq9 qq16 false qq11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
     (Nat.pow 29 3)))) qq31 0 (@Tropic.checked qq9 qq16 _ 29 rfl rfl) qq36 :) :); have qq39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq38) :); have qq40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) qq26
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq17 qq39) :); have qq41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq13 _ qq24) _ qq40 :); have qq45 := (fun
     (qq43 : Tropic.Good qq9 false false qq13) => Tropic.Lin.finish qq9 qq16 false qq11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3))))
     (@Tropic.Lin.plus qq9 qq16 _ qq11 _ (@Tropic.Lin.ofZero qq9 qq16 _ qq11 _ (Tropic.Lin.rzNeg _ _ _ qq19)) _ (@Tropic.Lin.plus qq9 qq16 _ qq11 _ qq28 _ (@Tropic.Lin.ofGood qq9 qq16 _ qq11 _ qq13 _
     (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) qq43))) 0 (@Tropic.checked qq9 qq16 _ 29 rfl rfl) qq36 :); have qq70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) _ _
     (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Classical.byContradiction qq33) qq35 qq69 :); have qq77 := (fun (qq71 : ¬Tropic.Cmp qq9 qq46 qq11 qq13) => have qq72 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) qq71 :); have qq73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) qq28 (Tropic.Pack.spot (Nat.pow 29 3)) qq72 :); have qq74 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq9 qq16 _ qq11 _ (Tropic.Lin.rzNeg _ _ _ qq19)) _ qq73 :); (Tropic.Lin.finish qq9 qq16 false qq11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
     (Tropic.Pack.spot (Nat.pow 29 3)))) qq74 0 qq75 qq36 :) :); have qq78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl)
     (Classical.byContradiction qq77) qq36 qq64 :); have qq81 := (fun (qq42 : Tropic.Promo qq9 true qq13 (max (qq5 - qq14) 0)) => have qq47 := (Tropic.Step.cmp_link _ qq46 _ _ (@Tropic.Step.promo_cmp qq9 qq13 _ _ qq42) qq45 :);
     have qq79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq9 qq16 _ qq46 qq13 _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq16 12 _ 29 rfl rfl)
     (@Tropic.Step.promo_cmp qq9 qq13 _ _ qq42) qq45 qq64) _ qq78 :); have qq80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 12 _ 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) K) qq47 _ (Tropic.Mag.plus _ _ _ _ qq70 _ qq79) (@Tropic.checked qq9 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq80 :) :); have qq82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro qq9 qq16 12 _ 29 rfl rfl) qq81 :); have qq84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) qq82 (Tropic.Pack.spot (Nat.pow 29 11)) qq83 :); have qq95 := (fun
     (qq89 : Tropic.Good qq9 true true qq13) => have qq90 := (Tropic.Step.sign_zero _ qq13 (Tropic.Op.maxY qq9 qq10 qq12) qq89 :); have qq91 := (Tropic.Lin.ofGood _ _ false qq11 false _ _
     (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) qq90 :); have qq92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) qq28 (Tropic.Pack.spot (Nat.pow 29 3)) qq91 :); have qq93 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq9 qq16 _ qq11 _ (Tropic.Lin.rzNeg _ _ _ qq19)) _ qq92 :); (Tropic.Lin.finish qq9 qq16 false qq11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
     (Tropic.Pack.spot (Nat.pow 29 3)))) qq93 0 qq75 qq36 :) :); have qq97 := (fun (qq7 : ¬Tropic.Promo qq9 true qq13 (max (qq14 - qq6) 0)) => have qq85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro qq9 qq16 0 _ 29 rfl rfl) qq7 :); have qq87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) qq85 (Tropic.Pack.spot (Nat.pow 29 14)) qq86 :);
     have qq88 := (Tropic.Lin.plus _ _ _ _ _ qq41 _ (Tropic.Lin.plus _ _ _ _ _ qq84 _ qq87) :); (Tropic.Lin.finish qq9 qq16 true qq13 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro qq9 _ 3 qq13 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
     (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))
     (Tropic.Pack.spot (Nat.pow 29 14))))) qq88 0 (@Tropic.checked qq9 qq16 _ 29 rfl rfl) qq95 :) :); have qq98 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq97) :); have qq99 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Classical.byContradiction qq33) qq35 (Tropic.Mag.rootMark qq9 qq2) :); have qq100 := (Tropic.Mag.plus _ _ _ _ qq99 _
     (@Tropic.Mag.plus qq9 qq16 qq2 _ (@Tropic.Mag.weak qq9 qq16 qq2 qq46 qq13 _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq16 0 _ 29 rfl rfl) qq98 qq45 (@Tropic.Mag.twoMark qq9 qq2)) _
     (@Tropic.Mag.weak qq9 qq16 qq2 qq46 qq11 _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) qq13 _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) (Classical.byContradiction qq77) qq36 (@Tropic.Mag.twoMark qq9 qq2))) :);
     have qq104 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq101 _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) qq102 (Tropic.Step.cmp_link _ qq46 _ _ qq98 qq45) _ qq100 qq103 :); (Tropic.Mag.finish _ _ qq104 :)
   exact Classical.byContradiction qq105)

end Ask
end OAI.NumberTheory.EllipticRank.Low
