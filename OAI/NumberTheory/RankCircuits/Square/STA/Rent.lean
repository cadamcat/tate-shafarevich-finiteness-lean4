-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Ascend

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees

namespace Station.Ticket

variable {z : Station} {s t : Slot} {x y : ℝˢ} {i j : ℕˢ}
  (a : z.Ticket s x i) {p : HPrime} {M N : Swatch}

include a

/-- Volume at straight lattice. -/
def base := (a.deck (z.untwist i .canon)).vol

theorem pull_bot :
    (a.root.cold.pull ⊥ : z.C.Zone z.w) = (z.ev s x).ker.zone := by
  change (z.perron s x i).ker.zone = _
  rw [a.perron_ker]

theorem pull_top :
    (a.root.cold.pull ⊤ : z.C.Zone z.w) = z.v x := by rw [Stage.pull_top]; rfl

theorem base_le (U : (z.X s).Sub) :
    a.base ≤ z.height (a.root.cold.pull U) + z.roof.fast.rate * U.dim := by
  have h := a.straight.loss U z.roof.fast
  have d := le_trans (le_abs_self _) ((a.cover (z.untwist i .canon)).label.abs_d_le U)
  exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl d)

theorem base_eq : ∃ U,
    a.base = z.height (a.root.cold.pull U) + z.roof.fast.rate * U.dim := by
  obtain ⟨U,h⟩ := (a.cover (z.untwist i .canon)).label.best ⊥ z.roof.fast
  refine ⟨U,?_⟩
  rw [base, deck, vol,Bundle.d, a.straight.clip_top,h.clip,a.straight.mark]
  rw [HX.Obj.Sub.bot_delta,← sub_add,sub_sub_cancel]
  rfl

theorem base_le_base_code {t} (b : z.Ticket t x j)
    (ec : (z.ev s x).ker = (z.ev t x).ker) : a.base ≤ b.base := by
  obtain ⟨U,h⟩ := b.base_eq
  let R : z.C.Zone z.w := b.root.cold.pull U
  let V := a.root.cold.send R
  have bot : a.root.cold.pull ⊥ = b.root.cold.pull ⊥ :=
    by rw [a.pull_bot,b.pull_bot,ec]
  have top : a.root.cold.pull ⊤ = b.root.cold.pull ⊤ :=
    a.pull_top.trans b.pull_top.symm
  have e : a.root.cold.pull V = R := by
    apply Stage.pull_send
    · rw [bot]; exact b.root.cold.pull_mono bot_le
    · rw [top]; exact b.root.cold.pull_mono le_top
  have d : V.dim = U.dim := by
    rw [← a.root.good.dim,e,bot,← b.root.good.dim]
  have l := a.base_le V
  rw [e,d] at l
  exact l.trans_eq h.symm

theorem base_le_base (b : z.Ticket s x j) : a.base ≤ b.base :=
  a.base_le_base_code b rfl

theorem shift_under (hm : z.Worn M) (hn : z.Worn N) (h : z.Under s M N) :
    (a.deck M).vol - z.index s M =ₐ[z.r.v] (a.deck N).vol - z.index s N := by
  have shr := a.shrink hm hn h
  have eq : (a.deck N).fee (fun p => z.changeY s p (M p) (N p)) ⊤ =
      z.index s N - z.index s M := by
    rw [z.index_change a.live hm hn h]
    refine Scale.sumOn_congr z.primes (shr.legal_wear_p ⊤) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z.toPlates J) (legal_auto s J)) a) (Plot.app
                                                                 (Plot.app (Swatch.legal_atP J) (legal_auto N J)) a))) (Plot.app (Sub.legal_top J) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z.toPlates J) (legal_auto s J)) a) (Plot.app
                                                                 (Plot.app (Swatch.legal_atP J) (legal_auto N J)) a)))) (Plot.app (Plot.app (Plot.app (Hom.legal_range J) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z.toPlates J)
      (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J)) a))) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto N J)) a)))
      (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_changeY z.toPlates J) (legal_auto s J)) a) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J)) a)) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto N J)) a))))
      (fun p hp => ?_)
    rw [wear,(a.deck N).red_top hp]
  have e := shr.volume
  rw [eq] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.r
   let q4 := Roof.fast (Settings.roof q2)
   let q5 := Scale.R.val (vol (deck a M) q4)
   let q6 := q5 - Scale.R.val (index z s M)
   let q7 := Scale.R.val (vol (deck a N) q4)
   let q8 := q7 - Scale.R.val (index z s N)
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := q6 - q8
   let q13 := q5 - (q7 - Scale.R.val (index z s N - index z s M))
   have q14 := Tropic.Op.subRow q11 q7 (Scale.R.val (index z s N))
   let q15 := Tropic.Step.one q11
   let q16 : (Tropic.Basis q11) := { base := 21, env := Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q15) (Tropic.fork q11 2 (fun h => q12) (Tropic.fork q11 3 (fun h => q6) fun h => Scale.R.val
                                       (index z s M)))) (Tropic.fork q11 7 (Tropic.fork q11 5 (fun h => q5) (Tropic.fork q11 6 (fun h => q8) fun h => Scale.R.val (index z s N))) (Tropic.fork q11 8 (fun h => q7) (Tropic.fork q11 9 (fun h =>
     Scale.R.val (index z s N) - Scale.R.val (index z s M)) fun h => q7 - Scale.R.val (index z s N - index z s M)))) }
   have q17 := Tropic.spot_intro q11 q16 7 (Scale.R.val (index z s N)) 21 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q16 6 q8 21 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q11 q16 8 q7 21 rfl rfl) q14
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q16 2 q12 21 rfl rfl) _ _ (Tropic.spot_intro q11 q16 6 q8 21 rfl rfl) _ _ (Tropic.spot_intro q11 q16 3 q6 21 rfl rfl) (Tropic.Op.subRow q11 q6 q8)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 _ q6 _ (@Tropic.spot_intro q11 _ 3 q6 21 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 4 _ 21 rfl rfl) q5 _ (@Tropic.spot_intro q11 _ 5 q5 21 rfl rfl) (@Tropic.Op.subRow q11 q5 _)) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 9 _ 21 rfl rfl) q7 _ (Tropic.spot_intro q11 q16 8 q7 21 rfl rfl)
     (@Tropic.Op.subRow q11 q7 _)) _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 q13 _ (@Tropic.spot_intro q11 q16 0 q13 21 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 10 _ 21 rfl rfl) q5 _
     (@Tropic.spot_intro q11 q16 5 q5 21 rfl rfl) (@Tropic.Op.subRow q11 q5 _)))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q16 _ (@Tropic.Lin.radd q11 q16 _ _ (@Tropic.spot_intro q11 q16 9 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q11 q16 4 _ 21 rfl rfl) _ _ q17 (@Tropic.Op.subRow q11 _ _))) _ q22
   have q24 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
   have q29 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   let q30 := q2.bar
   have q31 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q30 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q32 := Tropic.Step.cmp_link q11 q3 q30 q15 (And.left q29) (Tropic.Step.cmp_z _ _ _ _ q31)
   have q37 := @Iff.mp _ (¬Tropic.Cmp q11 q3 q15 q13) (@Iff.refl _) e
   have q40 := Tropic.checked q11 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) 21 rfl rfl
   have q42 := fun (q1 : ¬AlmostEq q3 q6 q8) => have q28 := (fun (q27 : ¬Tropic.Cmp q11 q3 q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q32 :);
     have q35 := (fun (q9 : ¬Tropic.Cmp q11 (Tropic.Step.two q11) q12 q13) => have q25 := (Tropic.Lin.ofSmall q11 q16 false q12 false q13 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q11 q16 0 q13 21 rfl rfl) q9 :);
     have q26 := (Tropic.Lin.plus q11 q16 false q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 5)))))))) q24 (Tropic.Pack.spot (Nat.pow 21 0)) q25 :); (Tropic.Lin.finish q11 q16 false q12 false (Tropic.Pack.spot (Nat.pow 21 2)) (@Tropic.spot_intro q11 _ 2 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot
     (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))))) (Tropic.Pack.spot (Nat.pow 21 0))) q26 0
     (@Tropic.checked q11 q16 _ 21 rfl rfl) q33 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q16 1 q15 21 rfl rfl) _ _
     (Tropic.spot_intro q11 q16 2 q12 21 rfl rfl) (Classical.byContradiction q28) q32 (Tropic.Mag.rootMark q11 q3) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q16 2 q12 21 rfl rfl) _ _
     (Tropic.spot_intro q11 q16 0 q13 21 rfl rfl) (Classical.byContradiction q35) q33 (Tropic.Mag.twoMark q11 q3) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q16 0 q13 21 rfl rfl) _ _
     (Tropic.spot_intro q11 q16 1 q15 21 rfl rfl) q37 q36 _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) q40 :); (Tropic.Mag.finish _ _ q41 :)
   exact Classical.byContradiction q42)

theorem shift (hm : z.Worn M) (hn : z.Worn N) :
    (a.deck M).vol - z.index s M =ₐ[z.r.v] (a.deck N).vol - z.index s N := by
  obtain ⟨O,ho,h,k⟩ := common_upper s hm hn
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.r
   let q4 := Roof.fast (Settings.roof q2)
   let q5 := Scale.R.val (vol (deck a M) q4) - Scale.R.val (index z s M)
   let q6 := Scale.R.val (vol (deck a N) q4) - Scale.R.val (index z s N)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := q5 - q6
   let q12 := Scale.R.val (vol (deck a O) q4) - Scale.R.val (index z s O)
   let q13 := q6 - q12
   let q14 := Tropic.Step.one q9
   let q15 := q5 - q12
   let q16 : (Tropic.Basis q9) := { base := 13, env := Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q13) (Tropic.fork q9 1 (fun h => q14) fun h => q11)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q6) fun h => q5) (Tropic.fork q9 5
     (fun h => q15) fun h => q12)) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 5 q15 13 rfl rfl) _ _ (Tropic.spot_intro q9 q16 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q9 q16 4 q5 13 rfl rfl) (Tropic.Op.subRow q9 q5 q12)
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 0 q13 13 rfl rfl) _ _ (Tropic.spot_intro q9 q16 6 q12 13 rfl rfl) _ _ (Tropic.spot_intro q9 q16 3 q6 13 rfl rfl) (Tropic.Op.subRow q9 q6 q12)
   have q19 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ q11 _ (@Tropic.spot_intro q9 _ 2 q11 13 rfl rfl) q6 _ (@Tropic.spot_intro q9 _ 3 q6 13 rfl rfl) q5 _ (@Tropic.spot_intro q9 _ 4 q5 13 rfl rfl)
     (@Tropic.Op.subRow q9 q5 q6))) _ q19
   have q24 := @Iff.mp _ (¬Tropic.Cmp q9 q3 q14 q13) (@Iff.refl _) (shift_under a hn ho k)
   have q37 := Tropic.checked q9 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q39 := fun (q1 : ¬AlmostEq q3 q5 q6) => have q23 := (fun (q22 : ¬Tropic.Cmp q9 q3 q14 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23)
     (Tropic.Step.cmp_z _ _ _ _ q24) :); have q27 := (fun (q21 : Tropic.Cmp q9 q10 q11 q15) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q16 5 q15 13 rfl rfl) _ _ (Tropic.spot_intro q9 q16 1 q14 13 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@shift_under z s x i a M O hm ho h)) (Tropic.Step.cmp_link _ _ _ _ q21 q25) _ (@Tropic.Mag.plus q9 q16 q3 _ (@Tropic.Mag.weak q9 q16 q3 q3 q14 _ (Tropic.spot_intro q9 q16 1 q14 13 rfl rfl) q11 _
     (@Tropic.spot_intro q9 q16 2 q11 13 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rootMark q9 q3)) _ (@Tropic.Mag.weak q9 q16 q3 q10 q11 _ (@Tropic.spot_intro q9 q16 2 q11 13 rfl rfl) q15 _
     (Tropic.spot_intro q9 q16 5 q15 13 rfl rfl) q21 q25 (@Tropic.Mag.twoMark q9 q3))) (@Tropic.checked q9 q16 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q16 5 q15 13 rfl rfl) q27 :); have q33 := (fun (q7 : ¬Tropic.Cmp q9 q10 q11 q13) => have q29 := (Tropic.Lin.ofSmall q9 q16 false q11 false q13 (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.spot_intro q9 q16 0 q13 13 rfl rfl) q7 :); have q30 := (Tropic.Lin.plus q9 q16 false q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q28 (Tropic.Pack.spot (Nat.pow 13 0)) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q11 _ q20) _ q30 :); (Tropic.Lin.finish q9 q16 false q11 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q9 _ 2 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q31 0 (@Tropic.checked q9 q16 _ 13 rfl rfl) q25 :) :);
     have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q25 :); have q35 := (Tropic.Mag.weak q9 q16 q3 q3 q14 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q9 q16 1 q14 13 rfl rfl) q11 (Tropic.Pack.spot
     (Nat.pow 13 2)) (Tropic.spot_intro q9 q16 2 q11 13 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q9 q3) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q16 2 q11 13 rfl rfl) _ _ (Tropic.spot_intro q9 q16 0 q13 13 rfl rfl) (Classical.byContradiction q33) q25 (Tropic.Mag.twoMark q9 q3) :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q16 0 q13 13 rfl rfl) _ _ (Tropic.spot_intro q9 q16 1 q14 13 rfl rfl) q24 q34 _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) q37 :); (Tropic.Mag.finish _ _ q38 :)
   exact Classical.byContradiction q39)

set_option maxHeartbeats 4000000 in
def rent : z.G.R :=
  a.base - z.G.res' (x * s.nu) (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toParams
                                    let q3 := q2.toSettings
                                    let q4 := q3.G
                                    let q5 := x * Slot.nu s
                                    have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                    have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                    let q9 := Scale.v q3.u
                                    let q10 := q3.bar
                                    let q11 := Tropic.Step.one q8
                                    have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                    let q13 := Scale.v q3.r
                                    have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12)
                                    let q15 := HB.ell (Slot.I s)
                                    let q16 := Slot.t s * Slot.ell s
                                    let q17 := HB.a (Slot.I s)
                                    let q18 := Tropic.Op.inv q8 q17
                                    let q19 := Slot.mu s / Slot.a s
                                    let q20 := Params.slotCap q2
                                    let q21 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                    let q22 := Tropic.Op.sub q8 (Slot.nu s) q19
                                    let q23 := Scale.v q3.h
                                    let q24 := Scale.v q4
                                    let q25 := Params.floorWide q2
                                    let q26 := Scale.v (Params.d q2)
                                    have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q28 := Tropic.Op.sub q8 (Scale.v ⊥) q21
                                    let q29 := Tropic.Op.sub q8 2 q13
                                    let q30 := Slot.mu s / Slot.b s
                                    let q31 := Tropic.Op.sub q8 q30 (Slot.nu s)
                                    let q32 := HB.b (Slot.I s)
                                    let q33 : (Tropic.Basis q8) := { base := 33, env := Tropic.fork q8 17 (Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q5) (Tropic.fork q8 2 (fun h => x)
                                                                       fun h => Slot.nu s)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Slot.t s) fun h => q15) (Tropic.fork q8 6 (fun h => q16) (Tropic.fork q8 7 (fun h => q18) fun h =>
                                                                       q19)))) (Tropic.fork q8 12 (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 q20) fun h => q20) (Tropic.fork q8 11 (fun h => q21) fun h => q22))
                                                                       (Tropic.fork q8 14 (Tropic.fork q8 13 (fun h => q10) fun h => q23) (Tropic.fork q8 15 (fun h => Tropic.Step.cost q8 q23) (Tropic.fork q8 16 (fun h => q24) fun h =>
                                                                       Tropic.Step.cost q8 q24))))) (Tropic.fork q8 26 (Tropic.fork q8 21 (Tropic.fork q8 19 (Tropic.fork q8 18 (fun h => q25) fun h => Tropic.Step.cost q8 q25)
                                      (Tropic.fork q8 20 (fun h => q26) fun h => Tropic.Step.cost q8 q26)) (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h => 2) fun h => Tropic.Op.sub q8 q11 q15) (Tropic.fork q8 24 (fun h => Tropic.Op.sub q8
                                      (Scale.v ⊥) 2) (Tropic.fork q8 25 (fun h => Scale.v ⊥) fun h => q28)))) (Tropic.fork q8 31 (Tropic.fork q8 28 (Tropic.fork q8 27 (fun h => Tropic.Op.sub q8 (Slot.t s) q20) fun h =>
                                      Tropic.Op.sub q8 q18 q20) (Tropic.fork q8 29 (fun h => Tropic.Step.cost q8 q13) (Tropic.fork q8 30 (fun h => q13) fun h => q29))) (Tropic.fork q8 33 (Tropic.fork q8 32 (fun h => q31) fun h => q30)
                                      (Tropic.fork q8 34 (fun h => Tropic.Op.sub q8 q32 q17) (Tropic.fork q8 35 (fun h => q17) fun h => q32))))) }
                                    have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl)
                                    let q35 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q24 q26) q13) q23) q20) q25
                                    have q36 := Tropic.Mag.ofUnit _ _ q35 _ (Tropic.Mag.negUnit _ _ _ q34)
                                    let q38 := Tropic.Step.zero q8
                                    have q40 := fun (q37 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q38 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q8
                                      (Slot.t s) true q37)
                                    have q43 := fun (q41 : Tropic.Good q8 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q38 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q8 q15 true q41)
                                    have q44 := Tropic.Step.prod_nz q8 (Slot.t s) q15 q16 rfl q40 q43
                                    have q45 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q33 4 (Slot.t s) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 6 q16 33 rfl rfl) rfl q44
                                    have q49 := fun (q47 : Tropic.Good q8 false false q18) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q38 q17) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (@Tropic.Step.inv_good q8 q17 q18 rfl _ _) (@Tropic.Step.of_zero q8 q18 _ q47))
                                    have q50 := Tropic.Step.prod_nz _ q16 _ q19 (Tropic.Op.divRow q8 q16 q17) q44 q49
                                    have q51 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q33 6 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 7 q18 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl)
                                      (Tropic.Op.divRow q8 q16 q17) q50
                                    have q52 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                    have q56 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q35 _ q20 (@Tropic.Mag.leftMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)))
                                    have q57 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q56)
                                    have q59 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 9 _ 33 rfl rfl) (@Tropic.Mag.rightMark q8 q35 _ q20 (@Tropic.Mag.leftMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)))
                                    have q63 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q20 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                    let q64 := Tropic.Step.two q8
                                    have q65 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 9 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q20) (Tropic.Step.cmp_z _ _ _ _ q63)
                                      (Tropic.Mag.twoMark q8 q35)
                                    have q67 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q33 22 2 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
                                    have q68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q33 _ (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 23 _ 33 rfl rfl) q15 _ (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) q11 _
                                      (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) (@Tropic.Op.subRow q8 q11 q15))) 2
                                    have q69 := Tropic.spot_intro q8 q33 25 (Scale.v ⊥) 33 rfl rfl
                                    have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q33 26 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 11 q21 33 rfl rfl) _ _ q69 (Tropic.Op.subRow q8 (Scale.v ⊥) q21)
                                    have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q33 _ (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 24 _ 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 22 2 33 rfl rfl) _ _
                                      (@Tropic.spot_intro q8 q33 25 _ 33 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q70
                                    have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q68) _ q71
                                    have q75 := fun (q73 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q15)) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q8 q15 q11) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q11 q15)
                                      (@Tropic.Step.sign_cover q8 _ q73))
                                    have q76 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q8 q33 23 _ 33 rfl rfl) (Classical.byContradiction q75)
                                    have q77 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 23)) q76 2
                                    have q78 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q72) _ q77
                                    have q79 := Tropic.spot_intro q8 q33 24 (Tropic.Op.sub q8 (Scale.v ⊥) 2) 33 rfl rfl
                                    have q80 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) Scale.v_bot)
                                    have q82 := @Iff.mp _ (Tropic.Good q8 false false q28) (Tropic.Op.eqSub q8 (Scale.v ⊥) q21) rfl
                                    have q83 := Tropic.Lin.ofGood q8 q33 true q15 true q28 (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.spot_intro q8 q33 26 q28 33 rfl rfl) (Tropic.Step.of_zero _ _ true q82)
                                    have q87 := fun (q66 : ¬Tropic.Promo q8 true q15 q21) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q33 11 q21 33 rfl rfl) q66 :); have q84 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26))) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 24))
                                      (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q79 q80) _ q84 :); (Tropic.Lin.finish q8 q33 true q15 true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 22)) 1)
                                                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 33 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24))
                                                                                               (Tropic.Pack.spot (Nat.pow 33 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                               (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25)))))) (Tropic.Pack.times
                                                                                               (Tropic.Pack.spot (Nat.pow 33 23)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26)))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q85) 1
                                                                                               (@Tropic.checked q8 q33 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q38 q15) (HB.ell_pos (Slot.I s))) :)
                                    have q88 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87)
                                    have q89 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 11 q21 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                      (Tropic.Step.cmp_link _ q64 _ _ q88 q43) (Tropic.Mag.twoMark q8 q35)
                                    have q90 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 11 q21 33 rfl rfl) q88 q43 (Tropic.Mag.twoMark q8 q35)
                                    have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q65 2) _ (Tropic.Mag.plus _ _ _ _ q89 _ q90)
                                    have q92 := Tropic.spot_intro q8 q33 3 (Slot.nu s) 33 rfl rfl
                                    have q94 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q8 q33 _ (@Tropic.Lin.radd q8 q33 q22 _ (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) q19 _
                                      (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) _ _ q92 (@Tropic.Op.subRow q8 _ q19)))
                                    have q97 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 29 _ 33 rfl rfl) (@Tropic.Mag.rightMark q8 q35 _ q13 q56)
                                    have q99 := Tropic.Lin.rzPlus _ _ _ q67 _ (@Tropic.Lin.rzPlus q8 q33 _ q68 _ (@Tropic.Lin.radd q8 q33 q29 _ (@Tropic.spot_intro q8 q33 31 q29 33 rfl rfl) q13 _
                                      (Tropic.spot_intro q8 q33 30 q13 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 22 2 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13)))
                                    have q102 := @Iff.mp _ (Tropic.Good q8 true true q29) (Tropic.Op.leSub q8 2 q13) (@Scale.two_le _)
                                    have q103 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q33 31 q29 33 rfl rfl) q102
                                    have q104 := Tropic.Lin.plus q8 q33 true q15 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 23)) 2) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))) q103
                                    have q106 := fun (q98 : ¬Tropic.Promo q8 true q15 q13) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q33 30 q13 33 rfl rfl) q98 :); have q101 := (Tropic.Lin.plus _ _ _ _ _
                                      (Tropic.Lin.ofZero _ _ true q15 _ q99) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) q100 :);
                                      (Tropic.Lin.finish q8 q33 true q15 true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.Pack.spot (Nat.pow 33 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))))
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 23)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q104) 1
                                         (@Tropic.checked q8 q33 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q38 q15) (HB.ell_pos (Slot.I s))) :)
                                    have q107 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106)
                                    have q108 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 30 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 29 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q13)
                                      (Tropic.Step.cmp_link _ q64 _ _ q107 q43) (Tropic.Mag.twoMark q8 q35)
                                    have q116 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
                                    have q117 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q20)) (Tropic.Op.leSub q8 (Slot.t s) q20) q116
                                    have q118 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q8 q33 27 _ 33 rfl rfl) q117
                                    have q122 := fun (q114 : ¬Tropic.Promo q8 true (Slot.t s) q20) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) q114 :);
                                      have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _
                                      (@Tropic.Lin.ofZero q8 q33 _ _ _ (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 27 _ 33 rfl rfl) q20 _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 4
                                      (Slot.t s) 33 rfl rfl) (@Tropic.Op.subRow q8 _ q20))) _ q119 :); (Tropic.Lin.finish q8 q33 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q8 q33 4 (Slot.t s) 33 rfl rfl)
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 27)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))))) q120 0 (@Tropic.checked q8 q33 _ 33 rfl rfl) (@Iff.mp _ _
                                      (Tropic.Op.ltNot q8 q38 (Slot.t s)) (Slot.t_pos s)) :)
                                    have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
                                    have q124 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 4 (Slot.t s) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) q123 q40 (Tropic.Mag.twoMark q8 q35)
                                    have q127 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
                                    have q128 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q18 q20)) (Tropic.Op.leSub q8 q18 q20) q127
                                    have q129 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q8 q33 28 _ 33 rfl rfl) q128
                                    have q134 := fun (q132 : Tropic.Good q8 true true q18) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q38 q17) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (@Tropic.Step.inv_good q8 q17 q18 rfl _ _) q132)
                                    have q136 := fun (q125 : ¬Tropic.Cmp q8 q64 q18 q20) => have q126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) q125 :); have q130 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q126 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q33 _ q18 _
                                      (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 28 _ 33 rfl rfl) q20 _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q33 7 q18 33 rfl rfl)
                                      (@Tropic.Op.subRow q8 q18 q20))) _ q130 :); (Tropic.Lin.finish q8 q33 true q18 true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q33 7 q18 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))))) q131 0
                                                                                     (@Tropic.checked q8 q33 _ 33 rfl rfl) q134 :)
                                    have q137 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q33 7 q18 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) (Classical.byContradiction q136) q49 (Tropic.Mag.twoMark q8 q35)
                                    have q142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q33 13 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12)
                                      (@Tropic.Mag.rightMark q8 q35 _ q13 q56)
                                    have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 13 q10 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                      (@Params.gaps_d q2))) q14 _ q142 (@Tropic.checked q8 q33 _ 33 rfl rfl)
                                    have q144 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q35 _ q20 (@Tropic.Mag.leftMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)))
                                    have q145 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 15 _ 33 rfl rfl) q144
                                    have q146 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q23 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))
                                    have q147 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 14 q23 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 15 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q23) (Tropic.Step.cmp_z _ _ _ _ q146)
                                      (Tropic.Mag.twoMark q8 q35)
                                    have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ (Tropic.Mag.plus _ _ _ _ q145 _ q147)
                                    have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 14 q23 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                      (@And.right _ _ q6))) q14 _ q148 (@Tropic.checked q8 q33 _ 33 rfl rfl)
                                    have q151 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q56)
                                    have q152 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 17 _ 33 rfl rfl) q151
                                    have q153 := @Iff.mp _ (¬Tropic.Cmp q8 q23 q24 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))
                                    have q154 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 16 q24 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 17 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q24) (Tropic.Step.cmp_z _ _ _ _ q153)
                                      (Tropic.Mag.twoMark q8 q35)
                                    have q155 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ (Tropic.Mag.plus _ _ _ _ q152 _ q154)
                                    have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 16 q24 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                      (@And.right _ _ q6))) q14 _ q155 (@Tropic.checked q8 q33 _ 33 rfl rfl)
                                    have q157 := @Iff.mp _ (¬Tropic.Cmp q8 q20 q25 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                    have q158 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 19 _ 33 rfl rfl) (@Tropic.Mag.rightMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35))
                                    have q159 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q25 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                    have q160 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 18 q25 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 19 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q25) (Tropic.Step.cmp_z _ _ _ _ q159)
                                      (Tropic.Mag.twoMark q8 q35)
                                    have q161 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ (Tropic.Mag.plus _ _ _ _ q158 _ q160)
                                    have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 18 q25 33 rfl rfl) q157 q14 _ q161 (@Tropic.checked q8 q33 _ 33 rfl rfl)
                                    have q164 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q26 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                    have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ (@Tropic.Mag.plus q8 q33 q35 _ (@Tropic.Mag.marked q8 q33 q35 q26 _ (@Tropic.spot_intro q8 q33 21 _ 33 rfl rfl) q57) _
                                      (@Tropic.Mag.weak q8 q33 q35 q64 q26 _ (Tropic.spot_intro q8 q33 20 q26 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 21 _ 33 rfl rfl) (@Tropic.Step.cost_lb q8 q26) (@Tropic.Step.cmp_z q8 q25 q26 q11 q164)
                                      (Tropic.Mag.twoMark q8 q35)))
                                    have q166 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 20 q26 33 rfl rfl) q164 q14 _ q165 (@Tropic.checked q8 q33 _ 33 rfl rfl)
                                    have q176 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzPlus q8 q33 _ (@Tropic.Lin.radd q8 q33 q31 _ (@Tropic.spot_intro q8 q33 32 q31 33 rfl rfl) _ _ q92 q30 _
                                      (@Tropic.spot_intro q8 q33 33 q30 33 rfl rfl) (@Tropic.Op.subRow q8 q30 _)) _ (@Tropic.Lin.radd q8 q33 q22 _ (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) q19 _
                                      (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) _ _ q92 (@Tropic.Op.subRow q8 _ q19)))
                                    have q180 := fun (q178 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q38 (Slot.t s)) (Slot.t_pos s)
                                      (Tropic.Step.sign_cover _ _ q178)
                                    have q183 := fun (q181 : ¬Tropic.Good q8 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q38 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q181)
                                    have q184 := Tropic.Step.prod_sign q8 (Slot.t s) q15 q16 rfl false false (Classical.byContradiction q180) (Classical.byContradiction q183)
                                    let q185 := Tropic.Op.inv q8 q32
                                    have q187 := Tropic.Lin.ofZero _ _ true q32 _ (@Tropic.Lin.rzNeg q8 q33 _ (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 34 _ 33 rfl rfl) q17 _ (@Tropic.spot_intro q8 q33 35 q17 33 rfl rfl) q32 _
                                      (Tropic.spot_intro q8 q33 36 q32 33 rfl rfl) (@Tropic.Op.subRow q8 q32 q17)))
                                    have q190 := fun (q188 : ¬Tropic.Good q8 true false q18) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q38 q17) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (@Tropic.Step.inv_good q8 q17 q18 rfl _ _) (@Tropic.Step.sign_cover q8 q18 q188))
                                    have q191 := Iff.mp (Tropic.Step.inv_good q8 q17 q18 rfl true false) (Classical.byContradiction q190)
                                    have q192 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q8 q33 35 q17 33 rfl rfl) q191
                                    have q195 := fun (q193 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q32 q17)) => Iff.mp (Tropic.Op.ltNot q8 q17 q32) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q32 q17)
                                      (@Tropic.Step.sign_cover q8 _ q193))
                                    have q196 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro q8 q33 34 _ 33 rfl rfl) (Classical.byContradiction q195)
                                    have q197 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 35)) q192 (Tropic.Pack.spot (Nat.pow 33 34)) q196
                                    have q199 := fun (q186 : ¬Tropic.Good q8 true false q32) => Tropic.Lin.finish q8 q33 true q32 false (Tropic.Pack.spot (Nat.pow 33 36)) (Tropic.spot_intro q8 q33 36 q32 33 rfl rfl) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 34)) (Tropic.Pack.spot (Nat.pow 33 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))))) (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 33 35)) (Tropic.Pack.spot (Nat.pow 33 34)))) (Tropic.Lin.plus _ _ _ _ _ q187 _ q197) 0 (@Tropic.checked q8 q33 _ 33 rfl rfl) q186
                                    have q200 := Iff.mpr (Tropic.Step.inv_good q8 q32 q185 rfl true false) (Classical.byContradiction q199)
                                    have q201 := Tropic.Step.prod_sign q8 q16 q185 q30 (Tropic.Op.divRow q8 q16 q32) false false q184 q200
                                    have q202 := fun (q177 : Tropic.Promo q8 false q22 q30) => Tropic.Step.promo_sign _ _ _ _ q177 q201
                                    have q203 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q33 33 q30 33 rfl rfl) q202
                                    have q204 := Tropic.Lin.plus _ _ _ _ _ q176 (Tropic.Pack.spot (Nat.pow 33 33)) q203
                                    have q205 := @Iff.mp _ (Tropic.Good q8 true true q31) (Tropic.Op.leSub q8 q30 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                    have q206 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q8 q33 32 q31 33 rfl rfl) q205
                                    have q219 := Tropic.checked q8 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 3)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) 2))))
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))))
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))))))))) 33 rfl rfl
                                    have q224 := fun (q1 : ¬Scale.Mod q4 q5) => have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q33 q35 _ (@Tropic.Mag.ofMul q8 q33 x _ (@Tropic.spot_intro q8 q33 2 x 33 rfl rfl) _ _
                                      (@Tropic.spot_intro q8 q33 3 _ 33 rfl rfl) q5 _ (@Tropic.spot_intro q8 q33 1 q5 33 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q24 q5 q11 q1))) _ (Tropic.Mag.ofUnit _ _ q35 _ q45) :); have q55 := (fun
                                      (q53 : Tropic.Good q8 false false x) => have q54 := (Tropic.Step.prod_left q8 x (Slot.nu s) q5 rfl q53 :); (Tropic.Step.cmp_z q8 q24 q5 q11 q1 q54 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (Tropic.spot_intro q8 q33 2 x 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) q52 q55 q57 :); have q60 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.times _ _ _ _ q59 2) :);
                                      have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q51) _ q60 :); have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q46) _ q61 :); have q96 := (Tropic.Mag.plus _ _ _ _
                                      (@Tropic.Mag.ofUnit q8 q33 q35 _ (@Tropic.Mag.ofMul q8 q33 x _ (Tropic.spot_intro q8 q33 2 x 33 rfl rfl) _ _ q92 q5 _ (Tropic.spot_intro q8 q33 1 q5 33 rfl rfl) rfl
                                      (@Tropic.Step.cmp_z q8 q24 q5 q11 q1))) _ (@Tropic.Mag.plus q8 q33 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q45) _ (Tropic.Mag.ofUnit _ _ q35 _ q51)) :); have q109 := (Tropic.Mag.plus _ _ _ _ q58 _
                                      (Tropic.Mag.plus _ _ _ _ q97 _ q108) :); have q112 := (fun (q110 : Tropic.Good q8 false false (Slot.nu s)) => have q111 := (Tropic.Step.prod_right q8 x (Slot.nu s) q5 rfl q110 :);
                                      (Tropic.Step.cmp_z q8 q24 q5 q11 q1 q111 :) :); have q168 := (fun (q95 : Tropic.Cmp q8 q64 (Slot.nu s) q19) => have q113 := (Tropic.Mag.weak _ _ _ _ _ _ q92 _ _
                                      (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) q95 q112 (Tropic.Mag.twoMark q8 q35) :); have q138 := (Tropic.Mag.plus _ _ _ _ q113 _ (Tropic.Mag.plus _ _ _ _ q124 _ q137) :);
                                      have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q33 q35 _ (Tropic.Mag.times _ _ _ _ q59 2) _ (@Tropic.Mag.plus q8 q33 q35 _ (Tropic.Mag.times _ _ _ _ q65 2) _
                                      (@Tropic.Mag.weak q8 q33 q35 q64 q15 _ (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q33 30 q13 33 rfl rfl) q107 q43 (Tropic.Mag.twoMark q8 q35)))) _ q138 :);
                                      have q140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q96 _ q109) _ q139 :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _
                                      (Tropic.spot_intro q8 q33 1 q5 33 rfl rfl) q1 q14 _ q140 (@Tropic.checked q8 q33 _ 33 rfl rfl) :); have q150 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q141 q143) q149 :);
                                      have q163 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q156) q162 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q163 q166) :) :);
                                      have q169 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) q168 :); have q173 := (fun (q93 : ¬Tropic.Cmp q8 q64 (Slot.nu s) q22) =>
                                      have q170 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) q93 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) q169 (Tropic.Pack.spot
                                      (Nat.pow 33 12)) q170 :); (Tropic.Lin.finish q8 q33 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 33 3)) q92 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot
                                      (Nat.pow 33 12)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q171) 0 (@Tropic.checked q8 q33 _ 33 rfl rfl) q112 :) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _ q92 _ _
                                      (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) (Classical.byContradiction q173) q112 (Tropic.Mag.twoMark q8 q35) :); have q212 := (fun (q209 : Tropic.Good q8 true false q22) =>
                                      have q210 := (Tropic.Step.sign_zero _ _ q209 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q19) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q173) q112 q210 :) :); have q214 := (fun (q175 : ¬Tropic.Cmp q8 q64 q22 q19) => have q207 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                      (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) q175 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32))) q206 (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 33 8))) q207 :); (Tropic.Lin.finish q8 q33 true q22 false (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 33)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.spot (Nat.pow 33 33))) (Tropic.Pack.plus (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 33 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Lin.plus _ _ _ _ _ q204 _ q208) 0 (@Tropic.checked q8 q33 _ 33 rfl rfl) q212 :) :);
                                      have q215 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) q112 :); have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) _ _
                                      (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) (Classical.byContradiction q214) q215 (Tropic.Mag.twoMark q8 q35) :); have q217 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q174 _ q124) _
                                      (Tropic.Mag.plus _ _ _ _ q137 _ q216) :); have q218 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q91 _ q217) :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 1 q5 33 rfl rfl) q1 q14 _ q218 q219 :); have q221 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q220 q143) q149 :);
                                      have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q156) q162 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q166) :)
                                    exact Classical.byContradiction q224))

omit a in
set_option maxRecDepth 100000 in
theorem legal_rent : Legal (@rent z) := by unfold rent base; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q6 := internalSpace Dyn
                                                                       let q10 := fixed ℝ
                                                                       let q20 := z.toPlates
                                                                       let q21 := q20.toChassis
                                                                       let q22 := q21.toParams
                                                                       let q23 := q22.toSettings
                                                                       let q24 := q23.G
                                                                       let q25 := Chassis.H q21
                                                                       let q26 := Settings.roof q23
                                                                       let q45 := q25.zoneSpace
                                                                       let q55 := Roof.fast q26
                                                                       have q104 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q23)))
                                                                       have q105 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q106 : Tropic.Kit := { K := NSA.Obj.El q10, field := instFieldHy, order := instLinearOrderHy, strict := q105 }
                                                                       let q107 := Scale.v q23.u
                                                                       let q108 := q23.bar
                                                                       let q109 := Tropic.Step.one q106
                                                                       have q110 := @Iff.mp _ (¬Tropic.Cmp q106 q107 q108 q109) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q23)))
                                                                       let q111 := Scale.v q23.r
                                                                       have q112 := Tropic.Step.cmp_link q106 q111 q108 q109 (And.left q104) (Tropic.Step.cmp_z _ _ _ _ q110)
                                                                       let q113 := Scale.v q24
                                                                       let q114 := Scale.v (Params.d q22)
                                                                       let q115 := Scale.v q23.h
                                                                       let q116 := Params.slotCap q22
                                                                       let q117 := Params.floorWide q22
                                                                       let q118 := Tropic.Mag.join q106 (Tropic.Mag.join q106 (Tropic.Mag.join q106 (Tropic.Mag.join q106 (Tropic.Mag.join q106 q113 q114) q111) q115) q116) q117
                                                                       let q119 := fun (h : ℕ) => q109
                                                                       let q127 := Tropic.fork q106 9 (fun h => Tropic.Step.cost q106 q116) fun h => q116
                                                                       let q128 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                                       let q130 := Tropic.fork q106 14 (Tropic.fork q106 13 (fun h => q108) fun h => q115) (Tropic.fork q106 15 (fun h => Tropic.Step.cost q106 q115) (Tropic.fork q106 16
                                                                         (fun h => q113) fun h => Tropic.Step.cost q106 q113))
                                                                       let q131 := Tropic.fork q106 19 (Tropic.fork q106 18 (fun h => q117) fun h => Tropic.Step.cost q106 q117) (Tropic.fork q106 20 (fun h => q114) fun h =>
                                                                         Tropic.Step.cost q106 q114)
                                                                       have q132 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       let q134 := Tropic.fork q106 24 (fun h => Tropic.Op.sub q106 (Scale.v ⊥) 2) (Tropic.fork q106 25 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q106 (Scale.v ⊥) q128)
                                                                       let q137 := Tropic.fork q106 29 (fun h => Tropic.Step.cost q106 q111) (Tropic.fork q106 30 (fun h => q111) fun h => Tropic.Op.sub q106 2 q111)
                                                                       let q145 := Tropic.Step.zero q106
                                                                       have q163 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q106 q118 _ q116 (@Tropic.Mag.leftMark q106 q118 _ q117 (@Tropic.Mag.rootMark q106 q118)))
                                                                       have q164 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q163)
                                                                       have q170 := @Iff.mp _ (¬Tropic.Cmp q106 q107 q116 q109) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q22)))
                                                                       let q171 := Tropic.Step.two q106
                                                                       have q185 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q106 _ _) Scale.v_bot)
                                                                       have q188 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q106 _ q128) rfl)
                                                                       have q207 := @Iff.mp _ (Tropic.Good q106 true true (Tropic.Op.sub q106 2 q111)) (Tropic.Op.leSub q106 2 q111) (@Scale.two_le _)
                                                                       have q248 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q106 q118 _ q116 (@Tropic.Mag.leftMark q106 q118 _ q117 (@Tropic.Mag.rootMark q106 q118)))
                                                                       have q250 := @Iff.mp _ (¬Tropic.Cmp q106 q111 q115 q109) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q104))
                                                                       have q255 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q163)
                                                                       have q257 := @Iff.mp _ (¬Tropic.Cmp q106 q115 q113 q109) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q104))
                                                                       have q261 := @Iff.mp _ (¬Tropic.Cmp q106 q116 q117 q109) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q22)))
                                                                       have q263 := @Iff.mp _ (¬Tropic.Cmp q106 q107 q117 q109) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q22)))
                                                                       have q268 := @Iff.mp _ (¬Tropic.Cmp q106 q117 q114 q109) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q22)))
                                                                       have q517 : (∀ {q331 : Slot} {q332 : NSA.Obj.El q10} {q333 : NSA.Obj.El (fixed ℕ)}, Ticket z q331 q332 q333 → Scale.Mod q24
                                                                         (q332 * Slot.nu q331)) := fun {q331 : Slot} {q332 : NSA.Obj.El q10} {q333 : NSA.Obj.El (fixed ℕ)} (q334 : Ticket z q331 q332 q333) =>
                                                                         let q336 := (q332 * Slot.nu q331 :); let q337 := (HB.ell (Slot.I q331) :); let q338 := (Slot.t q331 * Slot.ell q331 :); let q339 := (HB.a (Slot.I q331) :);
                                                                         let q340 := (Tropic.Op.inv q106 q339 :); let q341 := (Slot.mu q331 / Slot.a q331 :); let q342 := (Tropic.Op.sub q106 (Slot.nu q331) q341 :);
                                                                         let q343 := (Tropic.Op.sub q106 q109 q337 :); let q344 := (Tropic.Op.sub q106 (Slot.t q331) q116 :); let q345 := (Tropic.Op.sub q106 q340 q116 :);
                                                                         let q346 := (Slot.mu q331 / Slot.b q331 :); let q347 := (HB.b (Slot.I q331) :); let q348 := (Tropic.Op.sub q106 q347 q339 :);
                                                                         let q349 : (Tropic.Basis q106) := { base := 33, env := Tropic.fork q106 17 (Tropic.fork q106 8 (Tropic.fork q106 3 (Tropic.fork q106 1 (Tropic.fork q106 0 q119
                                                                                                               fun h => q336) (Tropic.fork q106 2 (fun h => q332) fun h => Slot.nu q331)) (Tropic.fork q106 5 (Tropic.fork q106 4 (fun h =>
                                                                                                               Slot.t q331) fun h => q337) (Tropic.fork q106 6 (fun h => q338) (Tropic.fork q106 7 (fun h => q340) fun h => q341))))
                                                                                                               (Tropic.fork q106 12 (Tropic.fork q106 10 q127 (Tropic.fork q106 11 (fun h => q128) fun h => q342)) q130)) (Tropic.fork q106 26
                                                                         (Tropic.fork q106 21 q131 (Tropic.fork q106 23 (Tropic.fork q106 22 (fun h => 2) fun h => q343) q134)) (Tropic.fork q106 31 (Tropic.fork q106 28 (Tropic.fork q106 27
                                                                         (fun h => q344) fun h => q345) q137) (Tropic.fork q106 33 (Tropic.fork q106 32 (fun h => Tropic.Op.sub q106 q346 (Slot.nu q331)) fun h => q346) (Tropic.fork q106 34
                                                                         (fun h => q348) (Tropic.fork q106 35 (fun h => q339) fun h => q347))))) }; have q350 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) :);
                                                                         have q351 := (Tropic.Mag.ofUnit _ _ q118 _ (Tropic.Mag.negUnit _ _ _ q350) :); have q352 := (Tropic.spot_intro q106 q349 4 (Slot.t q331) 33 rfl rfl :);
                                                                         have q355 := (fun (q353 : Tropic.Good q106 false false (Slot.t q331)) => @Iff.mp (0 < Slot.t q331) (¬Tropic.Good q106 true true (Slot.t q331))
                                                                         (Tropic.Op.ltNot q106 q145 (Slot.t q331)) (Slot.t_pos q331) (Tropic.Step.of_zero q106 (Slot.t q331) true q353) :); have q358 := (fun
                                                                         (q356 : Tropic.Good q106 false false q337) => @Iff.mp (0 < q337) (¬Tropic.Good q106 true true q337) (Tropic.Op.ltNot q106 q145 q337) (HB.ell_pos (Slot.I q331))
                                                                         (Tropic.Step.of_zero q106 q337 true q356) :); have q359 := (Tropic.Step.prod_nz q106 (Slot.t q331) q337 q338 rfl q355 q358 :);
                                                                         have q360 := (Tropic.Mag.ofMul _ _ _ _ q352 _ _ (Tropic.spot_intro q106 q349 5 q337 33 rfl rfl) _ _ (Tropic.spot_intro q106 q349 6 q338 33 rfl rfl) rfl q359 :);
                                                                         have q364 := (fun (q362 : Tropic.Good q106 false false q340) => @Iff.mp (0 < q339) (¬Tropic.Good q106 true true q339) (Tropic.Op.ltNot q106 q145 q339) (HB.a_pos
                                                                         (Slot.I q331)) (@Iff.mp _ _ (@Tropic.Step.inv_good q106 q339 q340 rfl _ _) (@Tropic.Step.of_zero q106 q340 _ q362)) :); have q365 := (Tropic.Step.prod_nz _ q338 _ q341
                                                                         (Tropic.Op.divRow q106 q338 q339) q359 q364 :); have q366 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q106 q349 6 q338 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 7 q340 33 rfl rfl) _ _ (Tropic.spot_intro q106 q349 8 q341 33 rfl rfl) (Tropic.Op.divRow q106 q338 q339) q365 :); have q367 := (And.right
                                                                         (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z q331 q332 q333) q334)) :); have q372 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q106 q349 9 _ 33 rfl rfl)
                                                                         (@Tropic.Mag.rightMark q106 q118 _ q116 (@Tropic.Mag.leftMark q106 q118 _ q117 (@Tropic.Mag.rootMark q106 q118))) :); have q377 := (Tropic.Lin.rscale _ _ _ _
                                                                         (Tropic.spot_intro q106 q349 22 2 33 rfl rfl) _ _ (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) _ _ (Tropic.Op.castRow q106 2) :);
                                                                         have q378 := (Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q106 q349 _ (@Tropic.Lin.radd q106 q349 q343 _ (@Tropic.spot_intro q106 q349 23 q343 33 rfl rfl) q337 _
                                                                         (Tropic.spot_intro q106 q349 5 q337 33 rfl rfl) q109 _ (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) (@Tropic.Op.subRow q106 q109 q337))) 2 :);
                                                                         have q379 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q106 q349 _ (@Tropic.Lin.radd q106 q349 _ _ (@Tropic.spot_intro q106 q349 24 _ 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 22 2 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q349 25 _ 33 rfl rfl) (@Tropic.Op.subRow q106 _ _))) _ (@Tropic.Lin.radd q106 q349 _ _
                                                                         (@Tropic.spot_intro q106 q349 26 _ 33 rfl rfl) q128 _ (Tropic.spot_intro q106 q349 11 q128 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q349 25 _ 33 rfl rfl)
                                                                         (@Tropic.Op.subRow q106 _ q128)) :); have q380 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q377 _ q378) _ q379 :); have q383 := (fun
                                                                         (q381 : ¬Tropic.Good q106 true false q343) => @Iff.mp (q337 < 1) _ (Tropic.Op.ltNot q106 q337 q109) (Slot.ell_lt q331) (@Iff.mpr _ _ (@Tropic.Op.leSub q106 q109 q337)
                                                                         (@Tropic.Step.sign_cover q106 q343 q381)) :); have q384 := (Tropic.Lin.ofGood _ _ _ q337 _ _ _ (Tropic.spot_intro q106 q349 23 q343 33 rfl rfl)
                                                                         (Classical.byContradiction q383) :); have q385 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 23)) q384 2 :); have q386 := (Tropic.Lin.plus _ _ _ _ _
                                                                         (Tropic.Lin.ofZero _ _ true q337 _ q380) _ q385 :); have q391 := (fun (q376 : ¬Tropic.Promo q106 true q337 q128) => have q387 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                         (Tropic.spot_intro q106 q349 11 q128 33 rfl rfl) q376 :); have q388 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q387
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26))) (@Tropic.Lin.ofGood q106 q349 _ q337 _ _ _ (@Tropic.spot_intro q106 q349 26 _ 33 rfl rfl) q188) :);
                                                                         have q389 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 24)) (@Tropic.Lin.ofGood q106 q349 _ q337 _ _ _
                                                                         (@Tropic.spot_intro q106 q349 24 _ 33 rfl rfl) q185) _ q388 :); (Tropic.Lin.finish q106 q349 true q337 true (Tropic.Pack.spot (Nat.pow 33 5))
                                                                         (Tropic.spot_intro q106 q349 5 q337 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 33 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) 2))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Pack.spot (Nat.pow 33 22))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 33 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 33 25)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 23)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26)))))) (Tropic.Lin.plus _ _ _ _ _ q386 _ q389) 1
                                                                         (@Tropic.checked q106 q349 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q106 q145 q337) (HB.ell_pos (Slot.I q331))) :) :); have q392 := (Tropic.Step.promo_cmp _ _ _ _
                                                                         (Classical.byContradiction q391) :); have q393 := (Tropic.Mag.weak _ _ _ q171 _ _ (Tropic.spot_intro q106 q349 11 q128 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) (And.left (Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q171 _ _ q392 q358)
                                                                         (Tropic.Mag.twoMark q106 q118) :); have q394 := (Tropic.Mag.weak _ _ _ q171 _ _ (Tropic.spot_intro q106 q349 5 q337 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 11 q128 33 rfl rfl) q392 q358 (Tropic.Mag.twoMark q106 q118) :); have q395 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q106 q349 q118 _
                                                                         (@Tropic.Mag.weak q106 q349 q118 q171 q116 _ (@Tropic.spot_intro q106 q349 10 q116 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q349 9 _ 33 rfl rfl)
                                                                         (Tropic.Step.cost_lb q106 q116) (Tropic.Step.cmp_z _ _ _ _ q170) (Tropic.Mag.twoMark q106 q118)) 2) _ (Tropic.Mag.plus _ _ _ _ q393 _ q394) :);
                                                                         have q396 := (Tropic.spot_intro q106 q349 3 (Slot.nu q331) 33 rfl rfl :); have q398 := (Tropic.Lin.ofZero _ _ false (Slot.nu q331) _ (@Tropic.Lin.rzNeg q106 q349 _
                                                                         (@Tropic.Lin.radd q106 q349 q342 _ (Tropic.spot_intro q106 q349 12 q342 33 rfl rfl) q341 _ (Tropic.spot_intro q106 q349 8 q341 33 rfl rfl) _ _ q396
                                                                         (@Tropic.Op.subRow q106 _ q341))) :); have q401 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q106 q349 29 _ 33 rfl rfl)
                                                                         (@Tropic.Mag.rightMark q106 q118 _ q111 q163) :); have q403 := (Tropic.Lin.rzPlus _ _ _ q377 _ (@Tropic.Lin.rzPlus q106 q349 _ q378 _ (@Tropic.Lin.radd q106 q349 _ _
                                                                         (@Tropic.spot_intro q106 q349 31 _ 33 rfl rfl) q111 _ (Tropic.spot_intro q106 q349 30 q111 33 rfl rfl) _ _ (Tropic.spot_intro q106 q349 22 2 33 rfl rfl)
                                                                         (@Tropic.Op.subRow q106 _ q111))) :); have q406 := (Tropic.Lin.plus _ _ _ _ _ q385 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31)))
                                                                         (@Tropic.Lin.ofGood q106 q349 _ q337 _ _ _ (@Tropic.spot_intro q106 q349 31 _ 33 rfl rfl) q207) :); have q408 := (fun (q402 : ¬Tropic.Promo q106 true q337 q111) =>
                                                                         have q404 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q106 q349 30 q111 33 rfl rfl) q402 :); have q405 := (Tropic.Lin.plus _ _ _ _ _
                                                                         (Tropic.Lin.ofZero _ _ true q337 _ q403) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) q404 :); (Tropic.Lin.finish q106 q349 true q337 true (Tropic.Pack.spot
                                                                         (Nat.pow 33 5)) (Tropic.spot_intro q106 q349 5 q337 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 33 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 33 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.Pack.spot (Nat.pow 33 30))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 33 22)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 23)) 2)
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))) (Tropic.Lin.plus _ _ _ _ _ q405 _ q406) 1 (@Tropic.checked q106 q349 _ 33 rfl rfl) (@Iff.mp _ _
                                                                         (Tropic.Op.ltNot q106 q145 q337) (HB.ell_pos (Slot.I q331))) :) :); have q409 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q408) :);
                                                                         have q410 := (Tropic.Mag.weak _ _ _ q171 _ _ (Tropic.spot_intro q106 q349 30 q111 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q349 29 _ 33 rfl rfl)
                                                                         (Tropic.Step.cost_lb q106 q111) (Tropic.Step.cmp_link _ q171 _ _ q409 q358) (Tropic.Mag.twoMark q106 q118) :); have q412 := (Tropic.Mag.weak _ _ _ q171 _ _
                                                                         (Tropic.spot_intro q106 q349 5 q337 33 rfl rfl) _ _ (Tropic.spot_intro q106 q349 30 q111 33 rfl rfl) q409 q358 (Tropic.Mag.twoMark q106 q118) :);
                                                                         have q413 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q106 q349 q118 _ (@Tropic.Mag.weak q106 q349 q118 q171 q116 _
                                                                         (@Tropic.spot_intro q106 q349 10 q116 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q349 9 _ 33 rfl rfl) (Tropic.Step.cost_lb q106 q116) (Tropic.Step.cmp_z _ _ _ _ q170)
                                                                         (Tropic.Mag.twoMark q106 q118)) 2) _ q412 :); have q414 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q372 2) _ q413 :); have q421 := (And.right
                                                                         (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z q331 q332 q333) q334)) :); have q422 := (@Iff.mp _ (Tropic.Good q106 true true q344) (Tropic.Op.leSub q106
                                                                         (Slot.t q331) q116) q421 :); have q423 := (Tropic.Lin.ofGood _ _ _ (Slot.t q331) _ _ _ (Tropic.spot_intro q106 q349 27 q344 33 rfl rfl) q422 :); have q427 := (fun
                                                                         (q419 : ¬Tropic.Promo q106 true (Slot.t q331) q116) => have q420 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q106 q349 10 q116 33 rfl rfl) q419 :);
                                                                         have q424 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q420 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))) q423 :);
                                                                         have q425 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q106 q349 _ _ _ (@Tropic.Lin.radd q106 q349 q344 _ (@Tropic.spot_intro q106 q349 27 q344 33 rfl rfl) q116 _
                                                                         (Tropic.spot_intro q106 q349 10 q116 33 rfl rfl) _ _ q352 (@Tropic.Op.subRow q106 _ q116))) _ q424 :); (Tropic.Lin.finish q106 q349 true (Slot.t q331) true
                                                                         (Tropic.Pack.spot (Nat.pow 33 4)) q352 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 27)) (Tropic.Pack.spot (Nat.pow 33 10)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 33 27))))) q425 0 (@Tropic.checked q106 q349 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q106 q145 (Slot.t q331)) (Slot.t_pos q331)) :) :);
                                                                         have q428 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q427) :); have q429 := (Tropic.Mag.weak _ _ _ q171 _ _ q352 _ _
                                                                         (Tropic.spot_intro q106 q349 10 q116 33 rfl rfl) q428 q355 (Tropic.Mag.twoMark q106 q118) :); have q432 := (And.left (@And.right _ _ (@Tropic.Op.impApp _ _
                                                                         (@live z q331 q332 q333) q334)) :); have q433 := (@Iff.mp _ (Tropic.Good q106 true true q345) (Tropic.Op.leSub q106 q340 q116) q432 :);
                                                                         have q434 := (Tropic.Lin.ofGood _ _ _ q340 _ _ _ (Tropic.spot_intro q106 q349 28 q345 33 rfl rfl) q433 :); have q439 := (fun
                                                                         (q437 : Tropic.Good q106 true true q340) => @Iff.mp (0 < q339) (¬Tropic.Good q106 true true q339) (Tropic.Op.ltNot q106 q145 q339) (HB.a_pos (Slot.I q331))
                                                                         (@Iff.mp _ _ (@Tropic.Step.inv_good q106 q339 q340 rfl _ _) q437) :); have q441 := (fun (q430 : ¬Tropic.Cmp q106 q171 q340 q116) =>
                                                                         have q431 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q106 q349 10 q116 33 rfl rfl) q430 :); have q435 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 33 10))) q431 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))) q434 :); have q436 := (Tropic.Lin.plus _ _ _ _ _
                                                                         (@Tropic.Lin.ofZero q106 q349 _ q340 _ (@Tropic.Lin.radd q106 q349 q345 _ (@Tropic.spot_intro q106 q349 28 q345 33 rfl rfl) q116 _
                                                                         (Tropic.spot_intro q106 q349 10 q116 33 rfl rfl) q340 _ (Tropic.spot_intro q106 q349 7 q340 33 rfl rfl) (@Tropic.Op.subRow q106 q340 q116))) _ q435 :);
                                                                         (Tropic.Lin.finish q106 q349 true q340 true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q106 q349 7 q340 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))))) q436 0
                                                                         (@Tropic.checked q106 q349 _ 33 rfl rfl) q439 :) :); have q442 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q106 q349 7 q340 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 10 q116 33 rfl rfl) (Classical.byContradiction q441) q364 (Tropic.Mag.twoMark q106 q118) :); have q446 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q106 q349 13 q108 33 rfl rfl) _ _ (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) (And.left q104) (Tropic.Step.cmp_z _ _ _ _ q110)
                                                                         (@Tropic.Mag.rightMark q106 q118 _ q111 q163) :); have q447 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 13 q108 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q22))) q112 _ q446
                                                                         (@Tropic.checked q106 q349 _ 33 rfl rfl) :); have q448 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q118 _ q350) _ (@Tropic.Mag.plus q106 q349 q118 _
                                                                         (@Tropic.Mag.marked q106 q349 q118 q115 _ (@Tropic.spot_intro q106 q349 15 _ 33 rfl rfl) q248) _ (@Tropic.Mag.weak q106 q349 q118 q171 q115 _
                                                                         (Tropic.spot_intro q106 q349 14 q115 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q349 15 _ 33 rfl rfl) (Tropic.Step.cost_lb q106 q115) (Tropic.Step.cmp_z _ _ _ _ q250)
                                                                         (Tropic.Mag.twoMark q106 q118))) :); have q449 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 14 q115 33 rfl rfl) q250 q112 _ q448 (@Tropic.checked q106 q349 _ 33 rfl rfl) :); have q451 := (Tropic.Mag.plus _ _ _ _
                                                                         (Tropic.Mag.ofUnit _ _ q118 _ q350) _ (@Tropic.Mag.plus q106 q349 q118 _ (@Tropic.Mag.marked q106 q349 q118 q113 _
                                                                         (@Tropic.spot_intro q106 q349 17 _ 33 rfl rfl) q255) _ (@Tropic.Mag.weak q106 q349 q118 q171 q113 _ (Tropic.spot_intro q106 q349 16 q113 33 rfl rfl) _ _
                                                                         (@Tropic.spot_intro q106 q349 17 _ 33 rfl rfl) (Tropic.Step.cost_lb q106 q113) (Tropic.Step.cmp_z _ _ _ _ q257) (Tropic.Mag.twoMark q106 q118))) :);
                                                                         have q452 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) _ _ (Tropic.spot_intro q106 q349 16 q113 33 rfl rfl) q257 q112 _ q451
                                                                         (@Tropic.checked q106 q349 _ 33 rfl rfl) :); have q453 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q106 q349 19 _ 33 rfl rfl)
                                                                         (@Tropic.Mag.rightMark q106 q118 _ q117 (@Tropic.Mag.rootMark q106 q118)) :); have q454 := (Tropic.Mag.plus _ _ _ _ q453 _ (@Tropic.Mag.weak q106 q349 q118 q171 q117 _
                                                                         (Tropic.spot_intro q106 q349 18 q117 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q349 19 _ 33 rfl rfl) (Tropic.Step.cost_lb q106 q117) (Tropic.Step.cmp_z _ _ _ _ q263)
                                                                         (Tropic.Mag.twoMark q106 q118)) :); have q455 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q118 _ q350) _ q454 :); have q456 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) _ _ (Tropic.spot_intro q106 q349 18 q117 33 rfl rfl) q261 q112 _ q455 (@Tropic.checked q106 q349 _ 33 rfl rfl) :);
                                                                         have q458 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q118 _ q350) _ (@Tropic.Mag.plus q106 q349 q118 _ (@Tropic.Mag.marked q106 q349 q118 q114 _
                                                                         (@Tropic.spot_intro q106 q349 21 _ 33 rfl rfl) q164) _ (@Tropic.Mag.weak q106 q349 q118 q171 q114 _ (Tropic.spot_intro q106 q349 20 q114 33 rfl rfl) _ _
                                                                         (@Tropic.spot_intro q106 q349 21 _ 33 rfl rfl) (@Tropic.Step.cost_lb q106 q114) (@Tropic.Step.cmp_z q106 q117 q114 q109 q268) (Tropic.Mag.twoMark q106 q118))) :);
                                                                         have q459 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) _ _ (Tropic.spot_intro q106 q349 20 q114 33 rfl rfl) q268 q112 _ q458
                                                                         (@Tropic.checked q106 q349 _ 33 rfl rfl) :); have q469 := (Tropic.Lin.ofZero _ _ true q342 _ (@Tropic.Lin.rzPlus q106 q349 _ (@Tropic.Lin.radd q106 q349 _ _
                                                                         (@Tropic.spot_intro q106 q349 32 _ 33 rfl rfl) _ _ q396 q346 _ (@Tropic.spot_intro q106 q349 33 q346 33 rfl rfl) (@Tropic.Op.subRow q106 q346 _)) _
                                                                         (@Tropic.Lin.radd q106 q349 q342 _ (Tropic.spot_intro q106 q349 12 q342 33 rfl rfl) q341 _ (Tropic.spot_intro q106 q349 8 q341 33 rfl rfl) _ _ q396
                                                                         (@Tropic.Op.subRow q106 _ q341))) :); have q473 := (fun (q471 : ¬Tropic.Good q106 true false (Slot.t q331)) => @Iff.mp (0 < Slot.t q331) (¬Tropic.Good q106 true true
                                                                         (Slot.t q331)) (Tropic.Op.ltNot q106 q145 (Slot.t q331)) (Slot.t_pos q331) (Tropic.Step.sign_cover _ _ q471) :); have q476 := (fun
                                                                         (q474 : ¬Tropic.Good q106 true false q337) => @Iff.mp (0 < q337) (¬Tropic.Good q106 true true q337) (Tropic.Op.ltNot q106 q145 q337) (HB.ell_pos (Slot.I q331))
                                                                         (Tropic.Step.sign_cover _ _ q474) :); have q477 := (Tropic.Step.prod_sign q106 (Slot.t q331) q337 q338 rfl false false (Classical.byContradiction q473)
                                                                         (Classical.byContradiction q476) :); let q478 := (Tropic.Op.inv q106 q347 :); have q479 := (Tropic.Step.inv_good q106 q347 q478 rfl true false :);
                                                                         have q481 := (Tropic.Lin.ofZero _ _ true q347 _ (@Tropic.Lin.rzNeg q106 q349 _ (@Tropic.Lin.radd q106 q349 q348 _
                                                                         (@Tropic.spot_intro q106 q349 34 q348 33 rfl rfl) q339 _ (@Tropic.spot_intro q106 q349 35 q339 33 rfl rfl) q347 _ (Tropic.spot_intro q106 q349 36 q347 33 rfl rfl)
                                                                         (@Tropic.Op.subRow q106 q347 q339))) :); have q482 := (Tropic.Step.inv_good q106 q339 q340 rfl true false :); have q485 := (fun
                                                                         (q483 : ¬Tropic.Good q106 true false q340) => @Iff.mp (0 < q339) (¬Tropic.Good q106 true true q339) (Tropic.Op.ltNot q106 q145 q339) (HB.a_pos (Slot.I q331))
                                                                         (@Iff.mp _ _ (@Tropic.Step.inv_good q106 q339 q340 rfl _ _) (@Tropic.Step.sign_cover q106 q340 q483)) :); have q486 := (Tropic.Lin.ofGood _ _ _ q347 _ _ _
                                                                         (Tropic.spot_intro q106 q349 35 q339 33 rfl rfl) (Iff.mp q482 (Classical.byContradiction q485)) :); have q489 := (fun (q487 : ¬Tropic.Good q106 true false q348) =>
                                                                         Iff.mp (Tropic.Op.ltNot q106 q339 q347) (HB.lt (Slot.I q331)) (@Iff.mpr _ _ (@Tropic.Op.leSub q106 q347 q339) (@Tropic.Step.sign_cover q106 q348 q487)) :);
                                                                         have q490 := (Tropic.Lin.ofGood _ _ _ q347 _ _ _ (Tropic.spot_intro q106 q349 34 q348 33 rfl rfl) (Classical.byContradiction q489) :);
                                                                         have q491 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 35)) q486 (Tropic.Pack.spot (Nat.pow 33 34)) q490 :); have q493 := (fun
                                                                         (q480 : ¬Tropic.Good q106 true false q347) => Tropic.Lin.finish q106 q349 true q347 false (Tropic.Pack.spot (Nat.pow 33 36))
                                                                         (Tropic.spot_intro q106 q349 36 q347 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 34))
                                                                         (Tropic.Pack.spot (Nat.pow 33 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 35)) (Tropic.Pack.spot
                                                                         (Nat.pow 33 34)))) (Tropic.Lin.plus _ _ _ _ _ q481 _ q491) 0 (@Tropic.checked q106 q349 _ 33 rfl rfl) q480 :); have q494 := (Tropic.Step.prod_sign q106 q338 q478 q346
                                                                         (Tropic.Op.divRow q106 q338 q347) false false q477 (Iff.mpr q479 (Classical.byContradiction q493)) :); have q495 := (fun (q470 : Tropic.Promo q106 false q342 q346) =>
                                                                         Tropic.Step.promo_sign _ _ _ _ q470 q494 :); have q496 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q106 q349 33 q346 33 rfl rfl) q495 :);
                                                                         have q497 := (Tropic.Lin.plus _ _ _ _ _ q469 (Tropic.Pack.spot (Nat.pow 33 33)) q496 :); have q498 := (Tropic.spot_intro q106 q349 32 (Tropic.Op.sub q106 q346
                                                                         (Slot.nu q331)) 33 rfl rfl :); have q499 := (@Iff.mp _ (Tropic.Good q106 true true (Tropic.Op.sub q106 q346 (Slot.nu q331))) (Tropic.Op.leSub q106 q346 (Slot.nu q331))
                                                                         (And.left (Slot.nu_bounds q331)) :); have q516 := (fun (q335 : ¬Scale.Mod q24 q336) => have q361 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q106 q349 q118 _
                                                                         (@Tropic.Mag.ofMul q106 q349 q332 _ (@Tropic.spot_intro q106 q349 2 q332 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q349 3 _ 33 rfl rfl) q336 _
                                                                         (@Tropic.spot_intro q106 q349 1 q336 33 rfl rfl) rfl (@Tropic.Step.cmp_z q106 q113 q336 q109 q335))) _ (Tropic.Mag.ofUnit _ _ q118 _ q360) :); have q370 := (fun
                                                                         (q368 : Tropic.Good q106 false false q332) => have q369 := (Tropic.Step.prod_left q106 q332 (Slot.nu q331) q336 rfl q368 :);
                                                                         (Tropic.Step.cmp_z q106 q113 q336 q109 q335 q369 :) :); have q371 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q106 q349 2 q332 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) q367 q370 q164 :); have q373 := (Tropic.Mag.plus _ _ _ _ q371 _ (Tropic.Mag.times _ _ _ _ q372 2) :);
                                                                         have q374 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q118 _ q366) _ q373 :); have q375 := (Tropic.Mag.plus _ _ _ _
                                                                         (Tropic.Mag.plus _ _ _ _ q351 _ q361) _ q374 :); have q400 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q106 q349 q118 _ (@Tropic.Mag.ofMul q106 q349 q332 _
                                                                         (Tropic.spot_intro q106 q349 2 q332 33 rfl rfl) _ _ q396 q336 _ (Tropic.spot_intro q106 q349 1 q336 33 rfl rfl) rfl (@Tropic.Step.cmp_z q106 q113 q336 q109 q335))) _
                                                                         (@Tropic.Mag.plus q106 q349 q118 _ (Tropic.Mag.ofUnit _ _ q118 _ q360) _ (Tropic.Mag.ofUnit _ _ q118 _ q366)) :); have q411 := (Tropic.Mag.plus _ _ _ _ q371 _
                                                                         (Tropic.Mag.plus _ _ _ _ q401 _ q410) :); have q417 := (fun (q415 : Tropic.Good q106 false false (Slot.nu q331)) => have q416 := (Tropic.Step.prod_right q106 q332
                                                                         (Slot.nu q331) q336 rfl q415 :); (Tropic.Step.cmp_z q106 q113 q336 q109 q335 q416 :) :); have q461 := (fun (q399 : Tropic.Cmp q106 q171 (Slot.nu q331) q341) =>
                                                                         have q418 := (Tropic.Mag.weak _ _ _ _ _ _ q396 _ _ (Tropic.spot_intro q106 q349 8 q341 33 rfl rfl) q399 q417 (Tropic.Mag.twoMark q106 q118) :);
                                                                         have q443 := (Tropic.Mag.plus _ _ _ _ q418 _ (Tropic.Mag.plus _ _ _ _ q429 _ q442) :); have q444 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q400 _ q411) _
                                                                         (Tropic.Mag.plus _ _ _ _ q414 _ q443) :); have q445 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q106 q349 0 q109 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 1 q336 33 rfl rfl) q335 q112 _ q444 (@Tropic.checked q106 q349 _ 33 rfl rfl) :); have q450 := (Tropic.Mag.joinOut _ _ _ _
                                                                         (Tropic.Mag.joinOut _ _ _ _ q445 q447) q449 :); have q457 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q450 q452) q456 :); (Tropic.Mag.finish _ _
                                                                         (Tropic.Mag.joinOut _ _ _ _ q457 q459) :) :); have q462 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q106 q349 8 q341 33 rfl rfl) q461 :);
                                                                         have q466 := (fun (q397 : ¬Tropic.Cmp q106 q171 (Slot.nu q331) q342) => have q463 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                         (Tropic.spot_intro q106 q349 12 q342 33 rfl rfl) q397 :); have q464 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) q462 (Tropic.Pack.spot
                                                                         (Nat.pow 33 12)) q463 :); (Tropic.Lin.finish q106 q349 false (Slot.nu q331) false (Tropic.Pack.spot (Nat.pow 33 3)) q396 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Lin.plus _ _ _ _ _ q398 _ q464) 0
                                                                         (@Tropic.checked q106 q349 _ 33 rfl rfl) q417 :) :); have q467 := (Tropic.Mag.weak _ _ _ _ _ _ q396 _ _ (Tropic.spot_intro q106 q349 12 q342 33 rfl rfl)
                                                                         (Classical.byContradiction q466) q417 (Tropic.Mag.twoMark q106 q118) :); have q505 := (fun (q502 : Tropic.Good q106 true false q342) =>
                                                                         have q503 := (Tropic.Step.sign_zero _ _ q502 (@Iff.mp _ _ (@Tropic.Op.leSub q106 _ q341) (@And.right _ _ (Slot.nu_bounds q331))) :); (Tropic.Step.cmp_link _ _ _ _
                                                                         (Classical.byContradiction q466) q417 q503 :) :); have q507 := (fun (q468 : ¬Tropic.Cmp q106 q171 q342 q341) => have q500 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                         (Tropic.spot_intro q106 q349 8 q341 33 rfl rfl) q468 :); have q501 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32)))
                                                                         (Tropic.Lin.ofGood _ _ _ q342 _ _ _ q498 q499) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q500 :); (Tropic.Lin.finish q106 q349 true q342 false
                                                                         (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.spot_intro q106 q349 12 q342 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 33)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.spot
                                                                         (Nat.pow 33 33))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))
                                                                         (Tropic.Lin.plus _ _ _ _ _ q497 _ q501) 0 (@Tropic.checked q106 q349 _ 33 rfl rfl) q505 :) :); have q508 := (Tropic.Step.cmp_link _ _ _ _
                                                                         (Classical.byContradiction q466) q417 :); have q509 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q106 q349 12 q342 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q349 8 q341 33 rfl rfl) (Classical.byContradiction q507) q508 (Tropic.Mag.twoMark q106 q118) :); have q510 := (Tropic.Mag.plus _ _ _ _
                                                                         (Tropic.Mag.plus _ _ _ _ q467 _ q429) _ (Tropic.Mag.plus _ _ _ _ q442 _ q509) :); have q511 := (Tropic.Mag.plus _ _ _ _ q375 _
                                                                         (Tropic.Mag.plus _ _ _ _ q395 _ q510) :); have q512 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q106 _ 0 q109 33 rfl rfl) _ _
                                                                         (@Tropic.spot_intro q106 _ 1 q336 33 rfl rfl) q335 q112 _ q511 (@Tropic.checked q106 q349 _ 33 rfl rfl) :); have q513 := (Tropic.Mag.joinOut _ _ _ _
                                                                         (Tropic.Mag.joinOut _ _ _ _ q512 q447) q449 :); have q514 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q513 q452) q456 :); (Tropic.Mag.finish _ _
                                                                         (Tropic.Mag.joinOut _ _ _ _ q514 q459) :) :); (Classical.byContradiction q516 :)
                                                                       let q520 := Space.hom (trivialSpace Unit) (Space.witness q6)
                                                                       let q523 := Space.hom q6 q520
                                                                       exact fun (q1 : Probe) => have q525 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q522 := (fun
                                                                         (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q519 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                         (Arr q12.obj q7.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El (fixed ℕ)) (q15 : Plot q14) => have q330 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj))
                                                                         (q18 : ∀ (j : NSA.Obj.El q16.obj), Ticket z (q4 (ieval q8 (ieval q13 (ieval q17 j)))) (q9 (ieval q13 (ieval q17 j))) (q14 (ieval q17 j))) (q19 : Plot q18) =>
                                                                         have q27 := (@legal_vol _ _ _ (Chassis.sigX q21) q25 q26 (curve z) (compact z) q16 :); have q28 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q16)
                                                                         (plot_id q16) :); have q29 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q16) q28 :); have q30 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q16) q29 :);
                                                                         have q31 := (Plot.app (@Sheets.legal_X true q20.toSheets q16) (Plot.app (Plot.asLegal q5 q16) q30) :); have q44 := (fun (q32 : Probe) (q33 : NSA.Obj.El
                                                                         (Arr q32.obj q16.obj)) (q34 : NSA.Obj.El q32.obj → HPrime) (q35 : Plot q34) => have q36 := (Plot.app (@legal_ieval_const q32.obj q16.obj q33 q32) (plot_id q32) :);
                                                                         have q37 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q32) q36 :); have q38 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q32) q37 :);
                                                                         have q39 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q32) q38 :); have q40 := (Plot.app (@Plates.legal_Y true q20 q32) (Plot.app (Plot.asLegal q5 q32) q39) :);
                                                                         have q41 := (Plot.app (legal_untwist z q32) (Plot.app (Plot.asLegal q15 q32) q37) :); have q42 := (@legal_auto _ _ _ Swatch.instAllLegal Swatch.canon q32 :);
                                                                         have q43 := (Plot.app (Swatch.legal_atP q32) (Plot.app q41 q42) :); (Plot.app (Plot.app q40 q35) (Plot.app q43 q35) :) :); have q46 := (@plot_fun q16 (fun i => HPrime)
                                                                         (fun i x => HX.Obj q25) q6 (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} q45 q45)) (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x =>
                                                                         instLawProdInternalSpaceDynZoneSpace) (fun i p => Plates.Y q20 (q4 (ieval q8 (ieval q13 (ieval q17 i)))) p ((untwist z (q14
                                                                         (ieval q17 i)) Swatch.canon).atP p)) q44 :); have q47 := (Plot.app (@legal_deck z q16) (Plot.app (Plot.asLegal q5 q16) q30) :); have q48 := (Plot.app q47 (Plot.app
                                                                         (Plot.asLegal q11 q16) q29) :); have q49 := (Plot.app q48 (Plot.app (Plot.asLegal q15 q16) q28) :); have q51 := (@Plot.app _ _ _ _ _ _ _ _ q49 (fun
                                                                         (q50 : NSA.Obj.El q16.obj) => q18 q50) (@plot_proof q16 _ (fun (q50 : NSA.Obj.El q16.obj) => q18 q50)) :); have q52 := (Plot.app (legal_untwist z q16) (Plot.app
                                                                         (Plot.asLegal q15 q16) q28) :); have q53 := (@legal_auto _ _ _ Swatch.instAllLegal Swatch.canon q16 :); have q54 := (Plot.app (Plot.app (Plot.app q27 q31) q46)
                                                                         (Plot.app q51 (Plot.app q52 q53)) :); have q56 := (@legal_auto _ _ _ (@Roof.Speed.instAllLegal q24 q26) q55 q16 :); have q57 := (Plot.app (@Scale.legal_sub q24 q16)
                                                                         (Plot.app q54 q56) :); have q60 := (fun (q58 : NSA.Obj.El q16.obj) => @instMulHy._proof_1 ℝ Real.instMul (q9 (ieval q13 (ieval q17 q58))) (Slot.nu (q4 (ieval q8
                                                                         (ieval q13 (ieval q17 q58))))) :); have q61 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q16 :);
                                                                         have q62 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q61 (Plot.app (Plot.asLegal q11 q16) q29) :);
                                                                         have q66 : (∀ (q63 : NSA.Obj.El q16.obj), Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push
                                                                           ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q10 Transfer.Prog.empty (Slot.t (q4 (ieval q8 (ieval q13 (ieval q17 q63))))))
                                                                           ((Slot.a (q4 (ieval q8 (ieval q13 (ieval q17 q63)))))⁻¹ - (Slot.b (q4 (ieval q8 (ieval q13 (ieval q17 q63)))))⁻¹)) q10) := (fun (q63 : NSA.Obj.El q16.obj) =>
                                                                         let q64 := (q4 (ieval q8 (ieval q13 (ieval q17 q63))) :); (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q64) ((Slot.a q64)⁻¹ - (Slot.b q64)⁻¹) :) :); have q69 := (fun
                                                                         (q67 : NSA.Obj.El q16.obj) => Slot.t._proof_1 (q4 (ieval q8 (ieval q13 (ieval q17 q67)))) :); have q70 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q61 (Plot.app
                                                                         (Plot.asLegal q5 q16) q30) :); have q71 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q4 (ieval q8 (ieval q13 (ieval q17 i))))) q61
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 q70) :); have q74 := (fun (q72 : NSA.Obj.El q16.obj) => @instSubHy._proof_1 ℝ Real.instSub ((Slot.a (q4 (ieval q8 (ieval q13
                                                                         (ieval q17 q72)))))⁻¹) ((Slot.b (q4 (ieval q8 (ieval q13 (ieval q17 q72)))))⁻¹) :); have q77 := (fun (q75 : NSA.Obj.El q16.obj) => @instInvHy._proof_1 ℝ Real.instInv
                                                                         (Slot.a (q4 (ieval q8 (ieval q13 (ieval q17 q75))))) :); have q80 := (fun (q78 : NSA.Obj.El q16.obj) => HB.a._proof_1 (Slot.I (q4 (ieval q8 (ieval q13
                                                                         (ieval q17 q78))))) :); have q83 := (fun (q81 : NSA.Obj.El q16.obj) => Slot.I._proof_1 (q4 (ieval q8 (ieval q13 (ieval q17 q81)))) :);
                                                                         have q84 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q4 (ieval q8 (ieval q13 (ieval q17 i))))) q61
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q70) :); have q85 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q4 (ieval q8 (ieval q13
                                                                         (ieval q17 i))))) q61 (@Transfer.Prog.plot_read _ _ _ _ _ _ q80 q84) :); have q86 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q61
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q85) :); have q89 := (fun (q87 : NSA.Obj.El q16.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.b (q4 (ieval q8 (ieval q13
                                                                         (ieval q17 q87))))) :); have q92 := (fun (q90 : NSA.Obj.El q16.obj) => HB.b._proof_1 (Slot.I (q4 (ieval q8 (ieval q13 (ieval q17 q90))))) :);
                                                                         have q93 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q4 (ieval q8 (ieval q13 (ieval q17 i))))) q61
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q84) :); have q94 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q86 (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q93) :);
                                                                         have q95 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q71 (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q94) :); have q96 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                                                                         (fun i => Slot.nu (q4 (ieval q8 (ieval q13 (ieval q17 i))))) q62 (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q95) :); have q97 := (Plot.app (@Scale.legal_res' q24 q16)
                                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q96) :); have q328 : (∀ (q98 : NSA.Obj.El q16.obj), Scale.Mod q24 (q9 (ieval q13 (ieval q17 q98)) * Slot.nu (q4 (ieval q8
                                                                                                                              (ieval q13 (ieval q17 q98)))))) := (fun (q98 : NSA.Obj.El q16.obj) => let q100 := (q9 (ieval q13
                                                                         (ieval q17 q98)) :); let q101 := (q4 (ieval q8 (ieval q13 (ieval q17 q98))) :); let q102 := (Slot.nu q101 :); let q103 := (q100 * q102 :); let q120 := (Slot.t q101 :);
                                                                         let q121 := (Slot.I q101 :); let q122 := (HB.ell q121 :); let q123 := (q120 * Slot.ell q101 :); let q124 := (HB.a q121 :); let q125 := (Tropic.Op.inv q106 q124 :);
                                                                         let q126 := (Slot.mu q101 / Slot.a q101 :); let q129 := (Tropic.Op.sub q106 q102 q126 :); let q133 := (Tropic.Op.sub q106 q109 q122 :);
                                                                         let q135 := (Tropic.Op.sub q106 q120 q116 :); let q136 := (Tropic.Op.sub q106 q125 q116 :); let q138 := (Slot.mu q101 / Slot.b q101 :); let q139 := (HB.b q121 :);
                                                                         let q140 := (Tropic.Op.sub q106 q139 q124 :);
                                                                         let q141 : (Tropic.Basis q106) := { base := 33, env := Tropic.fork q106 17 (Tropic.fork q106 8 (Tropic.fork q106 3 (Tropic.fork q106 1 (Tropic.fork q106 0 q119
                                                                                                               fun h => q103) (Tropic.fork q106 2 (fun h => q100) fun h => q102)) (Tropic.fork q106 5 (Tropic.fork q106 4 (fun h => q120)
                                                                                                               fun h => q122) (Tropic.fork q106 6 (fun h => q123) (Tropic.fork q106 7 (fun h => q125) fun h => q126)))) (Tropic.fork q106 12
                                                                                                               (Tropic.fork q106 10 q127 (Tropic.fork q106 11 (fun h => q128) fun h => q129)) q130)) (Tropic.fork q106 26
                                                                         (Tropic.fork q106 21 q131 (Tropic.fork q106 23 (Tropic.fork q106 22 (fun h => 2) fun h => q133) q134)) (Tropic.fork q106 31 (Tropic.fork q106 28 (Tropic.fork q106 27
                                                                         (fun h => q135) fun h => q136) q137) (Tropic.fork q106 33 (Tropic.fork q106 32 (fun h => Tropic.Op.sub q106 q138 q102) fun h => q138) (Tropic.fork q106 34 (fun h =>
                                                                         q140) (Tropic.fork q106 35 (fun h => q124) fun h => q139))))) }; have q142 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) :);
                                                                         have q143 := (Tropic.Mag.ofUnit _ _ q118 _ (Tropic.Mag.negUnit _ _ _ q142) :); have q147 := (fun (q144 : Tropic.Good q106 false false q120) => @Iff.mp (0 < q120)
                                                                         (¬Tropic.Good q106 true true q120) (Tropic.Op.ltNot q106 q145 q120) (Slot.t_pos q101) (Tropic.Step.of_zero q106 q120 true q144) :); have q150 := (fun
                                                                         (q148 : Tropic.Good q106 false false q122) => @Iff.mp (0 < q122) (¬Tropic.Good q106 true true q122) (Tropic.Op.ltNot q106 q145 q122) (HB.ell_pos q121)
                                                                         (Tropic.Step.of_zero q106 q122 true q148) :); have q151 := (Tropic.Step.prod_nz q106 q120 q122 q123 rfl q147 q150 :); have q152 := (Tropic.Mag.ofMul _ _ _ _
                                                                         (Tropic.spot_intro q106 q141 4 q120 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 5 q122 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 6 q123 33 rfl rfl) rfl q151 :);
                                                                         have q156 := (fun (q154 : Tropic.Good q106 false false q125) => @Iff.mp (0 < q124) (¬Tropic.Good q106 true true q124) (Tropic.Op.ltNot q106 q145 q124) (HB.a_pos q121)
                                                                         (@Iff.mp _ _ (@Tropic.Step.inv_good q106 q124 q125 rfl _ _) (@Tropic.Step.of_zero q106 q125 _ q154)) :); have q157 := (Tropic.Step.prod_nz _ q123 _ q126
                                                                         (Tropic.Op.divRow q106 q123 q124) q151 q156 :); have q158 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q106 q141 6 q123 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q141 7 q125 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 8 q126 33 rfl rfl) (Tropic.Op.divRow q106 q123 q124) q157 :);
                                                                         have q159 := (Tropic.Op.impApp _ _ (@wide z q101 q100 (q14 (ieval q17 q98))) (q18 q98) :); have q166 := (Tropic.Mag.marked _ _ _ _ _
                                                                         (@Tropic.spot_intro q106 q141 9 _ 33 rfl rfl) (@Tropic.Mag.rightMark q106 q118 _ q116 (@Tropic.Mag.leftMark q106 q118 _ q117 (@Tropic.Mag.rootMark q106 q118))) :);
                                                                         have q172 := (Tropic.Mag.weak _ _ _ q171 _ _ (Tropic.spot_intro q106 q141 10 q116 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q141 9 _ 33 rfl rfl)
                                                                         (Tropic.Step.cost_lb q106 q116) (Tropic.Step.cmp_z _ _ _ _ q170) (Tropic.Mag.twoMark q106 q118) :); have q174 := (Tropic.Lin.rscale _ _ _ _
                                                                         (Tropic.spot_intro q106 q141 22 2 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) _ _ (Tropic.Op.castRow q106 2) :);
                                                                         have q175 := (Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q106 q141 _ (@Tropic.Lin.radd q106 q141 q133 _ (@Tropic.spot_intro q106 q141 23 q133 33 rfl rfl) q122 _
                                                                         (Tropic.spot_intro q106 q141 5 q122 33 rfl rfl) q109 _ (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) (@Tropic.Op.subRow q106 q109 q122))) 2 :);
                                                                         have q176 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q106 q141 _ (@Tropic.Lin.radd q106 q141 _ _ (@Tropic.spot_intro q106 q141 24 _ 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q141 22 2 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q141 25 _ 33 rfl rfl) (@Tropic.Op.subRow q106 _ _))) _ (@Tropic.Lin.radd q106 q141 _ _
                                                                         (@Tropic.spot_intro q106 q141 26 _ 33 rfl rfl) q128 _ (Tropic.spot_intro q106 q141 11 q128 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q141 25 _ 33 rfl rfl)
                                                                         (@Tropic.Op.subRow q106 _ q128)) :); have q177 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q174 _ q175) _ q176 :); have q180 := (fun
                                                                         (q178 : ¬Tropic.Good q106 true false q133) => @Iff.mp (q122 < 1) _ (Tropic.Op.ltNot q106 q122 q109) (Slot.ell_lt q101) (@Iff.mpr _ _ (@Tropic.Op.leSub q106 q109 q122)
                                                                         (@Tropic.Step.sign_cover q106 q133 q178)) :); have q181 := (Tropic.Lin.ofGood _ _ _ q122 _ _ _ (Tropic.spot_intro q106 q141 23 q133 33 rfl rfl)
                                                                         (Classical.byContradiction q180) :); have q182 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 23)) q181 2 :); have q183 := (Tropic.Lin.plus _ _ _ _ _
                                                                         (Tropic.Lin.ofZero _ _ true q122 _ q177) _ q182 :); have q184 := (Tropic.spot_intro q106 q141 24 (Tropic.Op.sub q106 (Scale.v ⊥) 2) 33 rfl rfl :);
                                                                         have q187 := (Tropic.spot_intro q106 q141 26 (Tropic.Op.sub q106 (Scale.v ⊥) q128) 33 rfl rfl :); have q192 := (fun (q173 : ¬Tropic.Promo q106 true q122 q128) =>
                                                                         have q186 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q106 q141 11 q128 33 rfl rfl) q173 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 33 11))) q186 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26))) (Tropic.Lin.ofGood _ _ _ q122 _ _ _ q187 q188) :);
                                                                         have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Lin.ofGood _ _ _ q122 _ _ _ q184 q185) _ q189 :);
                                                                         (Tropic.Lin.finish q106 q141 true q122 true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q106 q141 5 q122 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 33 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24))
                                                                         (Tropic.Pack.spot (Nat.pow 33 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26))
                                                                         (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 23)) 2))
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 33 26)))))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q190) 1 (@Tropic.checked q106 q141 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q106 q145 q122)
                                                                         (HB.ell_pos q121)) :) :); have q193 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q192) :); have q194 := (Tropic.Mag.weak _ _ _ q171 _ _
                                                                         (Tropic.spot_intro q106 q141 11 q128 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) (And.left (Scale.v_of _ Scale.instBot._proof_1))
                                                                         (Tropic.Step.cmp_link _ q171 _ _ q193 q150) (Tropic.Mag.twoMark q106 q118) :); have q195 := (Tropic.Mag.weak _ _ _ q171 _ _
                                                                         (Tropic.spot_intro q106 q141 5 q122 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 11 q128 33 rfl rfl) q193 q150 (Tropic.Mag.twoMark q106 q118) :);
                                                                         have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q172 2) _ (Tropic.Mag.plus _ _ _ _ q194 _ q195) :); have q198 := (Tropic.Lin.ofZero _ _ false q102 _
                                                                         (@Tropic.Lin.rzNeg q106 q141 _ (@Tropic.Lin.radd q106 q141 q129 _ (Tropic.spot_intro q106 q141 12 q129 33 rfl rfl) q126 _
                                                                         (Tropic.spot_intro q106 q141 8 q126 33 rfl rfl) q102 _ (Tropic.spot_intro q106 q141 3 q102 33 rfl rfl) (@Tropic.Op.subRow q106 q102 q126))) :);
                                                                         have q201 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q106 q141 29 _ 33 rfl rfl) (@Tropic.Mag.rightMark q106 q118 _ q111 q163) :);
                                                                         have q203 := (Tropic.Lin.rzPlus _ _ _ q174 _ (@Tropic.Lin.rzPlus q106 q141 _ q175 _ (@Tropic.Lin.radd q106 q141 _ _
                                                                         (@Tropic.spot_intro q106 q141 31 _ 33 rfl rfl) q111 _ (Tropic.spot_intro q106 q141 30 q111 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 22 2 33 rfl rfl)
                                                                         (@Tropic.Op.subRow q106 _ q111))) :); have q206 := (Tropic.spot_intro q106 q141 31 (Tropic.Op.sub q106 2 q111) 33 rfl rfl :);
                                                                         have q208 := (Tropic.Lin.plus _ _ _ _ _ q182 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))) (Tropic.Lin.ofGood _ _ _ q122 _ _ _ q206 q207) :); have q210 := (fun
                                                                         (q202 : ¬Tropic.Promo q106 true q122 q111) => have q204 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q106 q141 30 q111 33 rfl rfl) q202 :);
                                                                         have q205 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q122 _ q203) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) q204 :);
                                                                         (Tropic.Lin.finish q106 q141 true q122 true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q106 q141 5 q122 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot
                                                                         (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.Pack.spot
                                                                         (Nat.pow 33 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 33 23)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))) (Tropic.Lin.plus _ _ _ _ _ q205 _ q208) 1
                                                                         (@Tropic.checked q106 q141 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q106 q145 q122) (HB.ell_pos q121)) :) :); have q211 := (Tropic.Step.promo_cmp _ _ _ _
                                                                         (Classical.byContradiction q210) :); have q212 := (Tropic.Mag.weak _ _ _ q171 _ _ (Tropic.spot_intro q106 q141 30 q111 33 rfl rfl) _ _
                                                                         (@Tropic.spot_intro q106 q141 29 _ 33 rfl rfl) (Tropic.Step.cost_lb q106 q111) (Tropic.Step.cmp_link _ q171 _ _ q211 q150) (Tropic.Mag.twoMark q106 q118) :);
                                                                         have q220 := (And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z q101 q100 _) (q18 q98))) :); have q221 := (@Iff.mp _ (Tropic.Good q106 true true q135)
                                                                         (Tropic.Op.leSub q106 q120 q116) q220 :); have q222 := (Tropic.Lin.ofGood _ _ _ q120 _ _ _ (Tropic.spot_intro q106 q141 27 q135 33 rfl rfl) q221 :); have q226 := (fun
                                                                         (q218 : ¬Tropic.Promo q106 true q120 q116) => have q219 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q106 q141 10 q116 33 rfl rfl) q218 :);
                                                                         have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q219 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))) q222 :);
                                                                         have q224 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q106 q141 _ q120 _ (@Tropic.Lin.radd q106 q141 q135 _
                                                                         (@Tropic.spot_intro q106 q141 27 q135 33 rfl rfl) q116 _ (Tropic.spot_intro q106 q141 10 q116 33 rfl rfl) q120 _ (Tropic.spot_intro q106 q141 4 q120 33 rfl rfl)
                                                                         (@Tropic.Op.subRow q106 q120 q116))) _ q223 :); (Tropic.Lin.finish q106 q141 true q120 true (Tropic.Pack.spot (Nat.pow 33 4))
                                                                         (Tropic.spot_intro q106 q141 4 q120 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 27)) (Tropic.Pack.spot
                                                                         (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 33 27))))) q224 0 (@Tropic.checked q106 q141 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q106 q145 q120) (Slot.t_pos q101)) :) :);
                                                                         have q227 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q226) :); have q228 := (Tropic.Mag.weak _ _ _ q171 _ _
                                                                         (Tropic.spot_intro q106 q141 4 q120 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 10 q116 33 rfl rfl) q227 q147 (Tropic.Mag.twoMark q106 q118) :);
                                                                         have q231 := (And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z q101 q100 _) (q18 q98))) :); have q232 := (@Iff.mp _ (Tropic.Good q106 true true q136)
                                                                         (Tropic.Op.leSub q106 q125 q116) q231 :); have q233 := (Tropic.Lin.ofGood _ _ _ q125 _ _ _ (Tropic.spot_intro q106 q141 28 q136 33 rfl rfl) q232 :); have q238 := (fun
                                                                         (q236 : Tropic.Good q106 true true q125) => @Iff.mp (0 < q124) (¬Tropic.Good q106 true true q124) (Tropic.Op.ltNot q106 q145 q124) (HB.a_pos q121) (@Iff.mp _ _
                                                                         (@Tropic.Step.inv_good q106 q124 q125 rfl _ _) q236) :); have q240 := (fun (q229 : ¬Tropic.Cmp q106 q171 q125 q116) =>
                                                                         have q230 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q106 q141 10 q116 33 rfl rfl) q229 :); have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 33 10))) q230 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))) q233 :); have q235 := (Tropic.Lin.plus _ _ _ _ _
                                                                         (@Tropic.Lin.ofZero q106 q141 _ q125 _ (@Tropic.Lin.radd q106 q141 q136 _ (@Tropic.spot_intro q106 q141 28 q136 33 rfl rfl) q116 _
                                                                         (Tropic.spot_intro q106 q141 10 q116 33 rfl rfl) q125 _ (Tropic.spot_intro q106 q141 7 q125 33 rfl rfl) (@Tropic.Op.subRow q106 q125 q116))) _ q234 :);
                                                                         (Tropic.Lin.finish q106 q141 true q125 true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q106 q141 7 q125 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))))) q235 0
                                                                         (@Tropic.checked q106 q141 _ 33 rfl rfl) q238 :) :); have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q106 q141 7 q125 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q141 10 q116 33 rfl rfl) (Classical.byContradiction q240) q156 (Tropic.Mag.twoMark q106 q118) :); have q246 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q106 q141 13 q108 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) (And.left q104) (Tropic.Step.cmp_z _ _ _ _ q110)
                                                                         (@Tropic.Mag.rightMark q106 q118 _ q111 q163) :); have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q141 13 q108 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q22))) q112 _ q246
                                                                         (@Tropic.checked q106 q141 _ 33 rfl rfl) :); have q249 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q106 q141 15 _ 33 rfl rfl) q248 :);
                                                                         have q251 := (Tropic.Mag.weak _ _ _ q171 _ _ (Tropic.spot_intro q106 q141 14 q115 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q141 15 _ 33 rfl rfl)
                                                                         (Tropic.Step.cost_lb q106 q115) (Tropic.Step.cmp_z _ _ _ _ q250) (Tropic.Mag.twoMark q106 q118) :); have q252 := (Tropic.Mag.plus _ _ _ _
                                                                         (Tropic.Mag.ofUnit _ _ q118 _ q142) _ (Tropic.Mag.plus _ _ _ _ q249 _ q251) :); have q253 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 14 q115 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                         (@And.right _ _ q104))) q112 _ q252 (@Tropic.checked q106 q141 _ 33 rfl rfl) :); have q256 := (Tropic.Mag.marked _ _ _ _ _
                                                                         (@Tropic.spot_intro q106 q141 17 _ 33 rfl rfl) q255 :); have q258 := (Tropic.Mag.weak _ _ _ q171 _ _ (Tropic.spot_intro q106 q141 16 q113 33 rfl rfl) _ _
                                                                         (@Tropic.spot_intro q106 q141 17 _ 33 rfl rfl) (Tropic.Step.cost_lb q106 q113) (Tropic.Step.cmp_z _ _ _ _ q257) (Tropic.Mag.twoMark q106 q118) :);
                                                                         have q259 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q118 _ q142) _ (Tropic.Mag.plus _ _ _ _ q256 _ q258) :); have q260 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 16 q113 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                         (@And.right _ _ q104))) q112 _ q259 (@Tropic.checked q106 q141 _ 33 rfl rfl) :); have q262 := (Tropic.Mag.marked _ _ _ _ _
                                                                         (@Tropic.spot_intro q106 q141 19 _ 33 rfl rfl) (@Tropic.Mag.rightMark q106 q118 _ q117 (@Tropic.Mag.rootMark q106 q118)) :);
                                                                         have q264 := (Tropic.Mag.weak _ _ _ q171 _ _ (Tropic.spot_intro q106 q141 18 q117 33 rfl rfl) _ _ (@Tropic.spot_intro q106 q141 19 _ 33 rfl rfl)
                                                                         (Tropic.Step.cost_lb q106 q117) (Tropic.Step.cmp_z _ _ _ _ q263) (Tropic.Mag.twoMark q106 q118) :); have q265 := (Tropic.Mag.plus _ _ _ _
                                                                         (Tropic.Mag.ofUnit _ _ q118 _ q142) _ (Tropic.Mag.plus _ _ _ _ q262 _ q264) :); have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 18 q117 33 rfl rfl) q261 q112 _ q265 (@Tropic.checked q106 q141 _ 33 rfl rfl) :);
                                                                         have q269 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q118 _ q142) _ (@Tropic.Mag.plus q106 q141 q118 _ (@Tropic.Mag.marked q106 q141 q118 q114 _
                                                                         (@Tropic.spot_intro q106 q141 21 _ 33 rfl rfl) q164) _ (@Tropic.Mag.weak q106 q141 q118 q171 q114 _ (Tropic.spot_intro q106 q141 20 q114 33 rfl rfl) _ _
                                                                         (@Tropic.spot_intro q106 q141 21 _ 33 rfl rfl) (@Tropic.Step.cost_lb q106 q114) (@Tropic.Step.cmp_z q106 q117 q114 q109 q268) (Tropic.Mag.twoMark q106 q118))) :);
                                                                         have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 20 q114 33 rfl rfl) q268 q112 _ q269
                                                                         (@Tropic.checked q106 q141 _ 33 rfl rfl) :); have q280 := (Tropic.Lin.ofZero _ _ true q129 _ (@Tropic.Lin.rzPlus q106 q141 _ (@Tropic.Lin.radd q106 q141 _ _
                                                                         (@Tropic.spot_intro q106 q141 32 _ 33 rfl rfl) q102 _ (Tropic.spot_intro q106 q141 3 q102 33 rfl rfl) q138 _ (@Tropic.spot_intro q106 q141 33 q138 33 rfl rfl)
                                                                         (@Tropic.Op.subRow q106 q138 q102)) _ (@Tropic.Lin.radd q106 q141 q129 _ (Tropic.spot_intro q106 q141 12 q129 33 rfl rfl) q126 _
                                                                         (Tropic.spot_intro q106 q141 8 q126 33 rfl rfl) q102 _ (Tropic.spot_intro q106 q141 3 q102 33 rfl rfl) (@Tropic.Op.subRow q106 q102 q126))) :); have q284 := (fun
                                                                         (q282 : ¬Tropic.Good q106 true false q120) => @Iff.mp (0 < q120) (¬Tropic.Good q106 true true q120) (Tropic.Op.ltNot q106 q145 q120) (Slot.t_pos q101)
                                                                         (Tropic.Step.sign_cover _ _ q282) :); have q287 := (fun (q285 : ¬Tropic.Good q106 true false q122) => @Iff.mp (0 < q122) (¬Tropic.Good q106 true true q122)
                                                                         (Tropic.Op.ltNot q106 q145 q122) (HB.ell_pos q121) (Tropic.Step.sign_cover _ _ q285) :); have q288 := (Tropic.Step.prod_sign q106 q120 q122 q123 rfl false false
                                                                         (Classical.byContradiction q284) (Classical.byContradiction q287) :); have q290 := (Tropic.Lin.ofZero _ _ true q139 _ (@Tropic.Lin.rzNeg q106 q141 _
                                                                         (@Tropic.Lin.radd q106 q141 q140 _ (@Tropic.spot_intro q106 q141 34 q140 33 rfl rfl) q124 _ (@Tropic.spot_intro q106 q141 35 q124 33 rfl rfl) q139 _
                                                                         (Tropic.spot_intro q106 q141 36 q139 33 rfl rfl) (@Tropic.Op.subRow q106 q139 q124))) :); have q291 := (Tropic.Step.inv_good q106 q124 q125 rfl true false :);
                                                                         have q294 := (fun (q292 : ¬Tropic.Good q106 true false q125) => @Iff.mp (0 < q124) (¬Tropic.Good q106 true true q124) (Tropic.Op.ltNot q106 q145 q124) (HB.a_pos q121)
                                                                         (@Iff.mp _ _ (@Tropic.Step.inv_good q106 q124 q125 rfl _ _) (@Tropic.Step.sign_cover q106 q125 q292)) :); have q295 := (Tropic.Lin.ofGood _ _ _ q139 _ _ _
                                                                         (Tropic.spot_intro q106 q141 35 q124 33 rfl rfl) (Iff.mp q291 (Classical.byContradiction q294)) :); have q298 := (fun (q296 : ¬Tropic.Good q106 true false q140) =>
                                                                         Iff.mp (Tropic.Op.ltNot q106 q124 q139) (HB.lt q121) (@Iff.mpr _ _ (@Tropic.Op.leSub q106 q139 q124) (@Tropic.Step.sign_cover q106 q140 q296)) :);
                                                                         have q299 := (Tropic.Lin.ofGood _ _ _ q139 _ _ _ (Tropic.spot_intro q106 q141 34 q140 33 rfl rfl) (Classical.byContradiction q298) :);
                                                                         have q300 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 35)) q295 (Tropic.Pack.spot (Nat.pow 33 34)) q299 :); have q302 := (fun
                                                                         (q289 : ¬Tropic.Good q106 true false q139) => Tropic.Lin.finish q106 q141 true q139 false (Tropic.Pack.spot (Nat.pow 33 36))
                                                                         (Tropic.spot_intro q106 q141 36 q139 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 34))
                                                                         (Tropic.Pack.spot (Nat.pow 33 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 35)) (Tropic.Pack.spot
                                                                         (Nat.pow 33 34)))) (Tropic.Lin.plus _ _ _ _ _ q290 _ q300) 0 (@Tropic.checked q106 q141 _ 33 rfl rfl) q289 :); have q303 := (Iff.mpr
                                                                         (@Tropic.Step.inv_good q106 q139 _ rfl _ _) (Classical.byContradiction q302) :); have q304 := (Tropic.Step.prod_sign q106 q123 (Tropic.Op.inv q106 q139) q138
                                                                         (Tropic.Op.divRow q106 q123 q139) false false q288 q303 :); have q305 := (fun (q281 : Tropic.Promo q106 false q129 q138) =>
                                                                         Tropic.Step.promo_sign _ _ _ _ q281 q304 :); have q306 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q106 q141 33 q138 33 rfl rfl) q305 :);
                                                                         have q307 := (Tropic.Lin.plus _ _ _ _ _ q280 (Tropic.Pack.spot (Nat.pow 33 33)) q306 :); have q308 := (Tropic.spot_intro q106 q141 32
                                                                         (Tropic.Op.sub q106 q138 q102) 33 rfl rfl :); have q309 := (@Iff.mp _ (Tropic.Good q106 true true (Tropic.Op.sub q106 q138 q102)) (Tropic.Op.leSub q106 q138 q102)
                                                                         (@And.left _ _ (@Slot.nu_bounds q101)) :); have q322 := (Tropic.checked q106 q141 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 33 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))
                                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10))
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 33 12))))))))) 33 rfl rfl :); have q327 := (fun (q99 : ¬Scale.Mod q24 q103) => have q153 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q106 q141 q118 _
                                                                         (@Tropic.Mag.ofMul q106 q141 q100 _ (@Tropic.spot_intro q106 q141 2 q100 33 rfl rfl) q102 _ (@Tropic.spot_intro q106 q141 3 q102 33 rfl rfl) q103 _
                                                                         (@Tropic.spot_intro q106 q141 1 q103 33 rfl rfl) rfl (@Tropic.Step.cmp_z q106 q113 q103 q109 q99))) _ (Tropic.Mag.ofUnit _ _ q118 _ q152) :); have q162 := (fun
                                                                         (q160 : Tropic.Good q106 false false q100) => have q161 := (Tropic.Step.prod_left q106 q100 q102 q103 rfl q160 :);
                                                                         (Tropic.Step.cmp_z q106 q113 q103 q109 q99 q161 :) :); have q165 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q106 q141 2 q100 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) (And.right (And.left q159)) q162 q164 :); have q167 := (Tropic.Mag.plus _ _ _ _ q165 _
                                                                         (Tropic.Mag.times _ _ _ _ q166 2) :); have q168 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q118 _ q158) _ q167 :); have q169 := (Tropic.Mag.plus _ _ _ _
                                                                         (Tropic.Mag.plus _ _ _ _ q143 _ q153) _ q168 :); have q200 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q106 q141 q118 _ (@Tropic.Mag.ofMul q106 q141 q100 _
                                                                         (Tropic.spot_intro q106 q141 2 q100 33 rfl rfl) q102 _ (Tropic.spot_intro q106 q141 3 q102 33 rfl rfl) q103 _ (Tropic.spot_intro q106 q141 1 q103 33 rfl rfl) rfl
                                                                         (@Tropic.Step.cmp_z q106 q113 q103 q109 q99))) _ (@Tropic.Mag.plus q106 q141 q118 _ (Tropic.Mag.ofUnit _ _ q118 _ q152) _ (Tropic.Mag.ofUnit _ _ q118 _ q158)) :);
                                                                         have q213 := (Tropic.Mag.plus _ _ _ _ q165 _ (Tropic.Mag.plus _ _ _ _ q201 _ q212) :); have q216 := (fun (q214 : Tropic.Good q106 false false q102) =>
                                                                         have q215 := (Tropic.Step.prod_right q106 q100 q102 q103 rfl q214 :); (Tropic.Step.cmp_z q106 q113 q103 q109 q99 q215 :) :); have q272 := (fun
                                                                         (q199 : Tropic.Cmp q106 q171 q102 q126) => have q217 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q106 q141 3 q102 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q141 8 q126 33 rfl rfl) q199 q216 (Tropic.Mag.twoMark q106 q118) :); have q242 := (Tropic.Mag.plus _ _ _ _ q217 _
                                                                         (Tropic.Mag.plus _ _ _ _ q228 _ q241) :); have q243 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q106 q141 q118 _ (Tropic.Mag.times _ _ _ _ q166 2) _
                                                                         (@Tropic.Mag.plus q106 q141 q118 _ (Tropic.Mag.times _ _ _ _ q172 2) _ (@Tropic.Mag.weak q106 q141 q118 q171 q122 _
                                                                         (Tropic.spot_intro q106 q141 5 q122 33 rfl rfl) q111 _ (Tropic.spot_intro q106 q141 30 q111 33 rfl rfl) q211 q150 (Tropic.Mag.twoMark q106 q118)))) _ q242 :);
                                                                         have q244 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q200 _ q213) _ q243 :); have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 1 q103 33 rfl rfl) q99 q112 _ q244 (@Tropic.checked q106 q141 _ 33 rfl rfl) :);
                                                                         have q254 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q245 q247) q253 :); have q267 := (Tropic.Mag.joinOut _ _ _ _
                                                                         (Tropic.Mag.joinOut _ _ _ _ q254 q260) q266 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q267 q270) :) :);
                                                                         have q273 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q106 q141 8 q126 33 rfl rfl) q272 :); have q277 := (fun
                                                                         (q197 : ¬Tropic.Cmp q106 q171 q102 q129) => have q274 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q106 q141 12 q129 33 rfl rfl) q197 :);
                                                                         have q275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) q273 (Tropic.Pack.spot (Nat.pow 33 12)) q274 :); (Tropic.Lin.finish q106 q141 false q102 false
                                                                         (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q106 q141 3 q102 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Lin.plus _ _ _ _ _ q198 _ q275) 0 (@Tropic.checked q106 q141 _ 33 rfl rfl) q216 :) :);
                                                                         have q278 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q106 q141 3 q102 33 rfl rfl) _ _ (Tropic.spot_intro q106 q141 12 q129 33 rfl rfl)
                                                                         (Classical.byContradiction q277) q216 (Tropic.Mag.twoMark q106 q118) :); have q315 := (fun (q312 : Tropic.Good q106 true false q129) =>
                                                                         have q313 := (Tropic.Step.sign_zero _ _ q312 (@Iff.mp _ _ (@Tropic.Op.leSub q106 q102 q126) (@And.right _ _ (@Slot.nu_bounds q101))) :); (Tropic.Step.cmp_link _ _ _ _
                                                                         (Classical.byContradiction q277) q216 q313 :) :); have q317 := (fun (q279 : ¬Tropic.Cmp q106 q171 q129 q126) => have q310 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                         (Tropic.spot_intro q106 q141 8 q126 33 rfl rfl) q279 :); have q311 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32)))
                                                                         (Tropic.Lin.ofGood _ _ _ q129 _ _ _ q308 q309) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q310 :); (Tropic.Lin.finish q106 q141 true q129 false
                                                                         (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.spot_intro q106 q141 12 q129 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 33)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.spot
                                                                         (Nat.pow 33 33))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))
                                                                         (Tropic.Lin.plus _ _ _ _ _ q307 _ q311) 0 (@Tropic.checked q106 q141 _ 33 rfl rfl) q315 :) :); have q318 := (Tropic.Step.cmp_link _ _ _ _
                                                                         (Classical.byContradiction q277) q216 :); have q319 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q106 q141 12 q129 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q141 8 q126 33 rfl rfl) (Classical.byContradiction q317) q318 (Tropic.Mag.twoMark q106 q118) :); have q320 := (Tropic.Mag.plus _ _ _ _
                                                                         (Tropic.Mag.plus _ _ _ _ q278 _ q228) _ (Tropic.Mag.plus _ _ _ _ q241 _ q319) :); have q321 := (Tropic.Mag.plus _ _ _ _ q169 _
                                                                         (Tropic.Mag.plus _ _ _ _ q196 _ q320) :); have q323 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q106 q141 0 q109 33 rfl rfl) _ _
                                                                         (Tropic.spot_intro q106 q141 1 q103 33 rfl rfl) q99 q112 _ q321 q322 :); have q324 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q323 q247) q253 :);
                                                                         have q325 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q324 q260) q266 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q325 q270) :) :);
                                                                         (Classical.byContradiction q327 :) :); have q329 := (@Plot.app _ _ _ _ _ _ _ _ q97 q328 (@plot_proof q16 _ q328) :); (Plot.app q57 q329 :) :); (@plot_fun q12 (fun i =>
                                                                         Ticket z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i)) (fun i x => Scale.R q24) (trivialSpace Unit) (Space.witness q6) (fun i => instLawTrivialSpaceUnit
                                                                         (Ticket z (q4 (ieval q8 (ieval q13 i))) (q9 (ieval q13 i)) (q14 i))) (fun i x => Scale.instLawRWitnessInternalSpaceDyn q24) (fun i a => vol (deck a (untwist z
                                                                         (q14 i) Swatch.canon)) q55 - Scale.res' q24 (q9 (ieval q13 i) * Slot.nu (q4 (ieval q8 (ieval q13 i)))) (q517 a)) q330 :) :); (@plot_fun q7 (fun i => NSA.Obj.El
                                                                         (fixed ℕ)) (fun i x => Ticket z (q4 (ieval q8 i)) (q9 i) x → Scale.R q24) q6 q520 (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x => instLawForallHom)
                                                                         (fun i {i_1} a => vol (deck a (untwist z i_1 Swatch.canon)) q55 - Scale.res' q24 (q9 i * Slot.nu (q4 (ieval q8 i))) (q517 a)) q519 :) :); (@plot_fun q2 (fun i =>
                                                                         NSA.Obj.El q10) (fun i x => {i_1 : NSA.Obj.El (fixed ℕ)} → Ticket z (q4 i) x i_1 → Scale.R q24) q6 q523 (fun i => instLawElInternalSpaceDyn q10) (fun i x =>
                                                                         instLawForallHom) (fun i {x} {i_1} a => vol (deck a (untwist z i_1 Swatch.canon)) q55 - Scale.res' q24 (x * Slot.nu (q4 i)) (q517 a)) q522 :) :);
                                                                         (@plot_fun q1 (fun i => Slot) (fun i x => {x_1 : NSA.Obj.El q10} → {i : NSA.Obj.El (fixed ℕ)} → Ticket z x x_1 i → Scale.R q24) q6 (Space.hom q6 q523) (fun i =>
                                                                            instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i {s} {x} {i_1} a => vol (deck a (untwist z i_1 Swatch.canon)) q55 - Scale.res' q24
                                                                            (x * Slot.nu s) (q517 a)) q525 :))

theorem rent_eq (b : z.Ticket s x j) : a.rent = b.rent := by
  unfold rent
  rw [le_antisymm (a.base_le_base b) (b.base_le_base a)]

theorem rent_add : a.rent + z.G.res (x*s.nu) = a.base := sub_add_cancel ..

set_option maxHeartbeats 4000000 in
theorem rent_upper : a.rent ≤ z.G.res (z.K0 * s.self) := by
  have h : a.base ≤ z.G.res (x*s.nu + z.K0 * s.self) :=
    (a.straight.vol_le z.roof.fast).trans a.height_bound
  rw [Scale.res_add (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := z.toParams
                         let q3 := q2.toSettings
                         let q4 := q3.G
                         let q5 := x * Slot.nu s
                         have q6 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                         let q9 := Scale.v q3.u
                         let q10 := q3.bar
                         let q11 := Tropic.Step.one q8
                         have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                         let q13 := Scale.v q3.r
                         have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12)
                         let q15 := HB.ell (Slot.I s)
                         let q16 := Slot.t s * Slot.ell s
                         let q17 := HB.a (Slot.I s)
                         let q18 := Tropic.Op.inv q8 q17
                         let q19 := Slot.mu s / Slot.a s
                         let q20 := Params.slotCap q2
                         let q21 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                         let q22 := Tropic.Op.sub q8 (Slot.nu s) q19
                         let q23 := Scale.v q3.h
                         let q24 := Scale.v q4
                         let q25 := Params.floorWide q2
                         let q26 := Scale.v (Params.d q2)
                         have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q28 := Tropic.Op.sub q8 (Scale.v ⊥) q21
                         let q29 := Tropic.Op.sub q8 2 q13
                         let q30 := Slot.mu s / Slot.b s
                         let q31 := Tropic.Op.sub q8 q30 (Slot.nu s)
                         let q32 := HB.b (Slot.I s)
                         let q33 : (Tropic.Basis q8) := { base := 33, env := Tropic.fork q8 17 (Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q11) fun h => q5) (Tropic.fork q8 2 (fun h => x) fun h =>
                                                            Slot.nu s)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Slot.t s) fun h => q15) (Tropic.fork q8 6 (fun h => q16) (Tropic.fork q8 7 (fun h => q18) fun h => q19))))
                                                            (Tropic.fork q8 12 (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 q20) fun h => q20) (Tropic.fork q8 11 (fun h => q21) fun h => q22)) (Tropic.fork q8 14
                                                            (Tropic.fork q8 13 (fun h => q10) fun h => q23) (Tropic.fork q8 15 (fun h => Tropic.Step.cost q8 q23) (Tropic.fork q8 16 (fun h => q24) fun h => Tropic.Step.cost q8 q24)))))
                                                            (Tropic.fork q8 26 (Tropic.fork q8 21 (Tropic.fork q8 19 (Tropic.fork q8 18 (fun h => q25) fun h => Tropic.Step.cost q8 q25) (Tropic.fork q8 20 (fun h => q26) fun h =>
                           Tropic.Step.cost q8 q26)) (Tropic.fork q8 23 (Tropic.fork q8 22 (fun h => 2) fun h => Tropic.Op.sub q8 q11 q15) (Tropic.fork q8 24 (fun h => Tropic.Op.sub q8 (Scale.v ⊥) 2) (Tropic.fork q8 25 (fun h => Scale.v ⊥)
                           fun h => q28)))) (Tropic.fork q8 31 (Tropic.fork q8 28 (Tropic.fork q8 27 (fun h => Tropic.Op.sub q8 (Slot.t s) q20) fun h => Tropic.Op.sub q8 q18 q20) (Tropic.fork q8 29 (fun h => Tropic.Step.cost q8 q13)
                           (Tropic.fork q8 30 (fun h => q13) fun h => q29))) (Tropic.fork q8 33 (Tropic.fork q8 32 (fun h => q31) fun h => q30) (Tropic.fork q8 34 (fun h => Tropic.Op.sub q8 q32 q17) (Tropic.fork q8 35 (fun h => q17)
                           fun h => q32))))) }
                         have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl)
                         let q35 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q24 q26) q13) q23) q20) q25
                         have q36 := Tropic.Mag.ofUnit _ _ q35 _ (Tropic.Mag.negUnit _ _ _ q34)
                         let q38 := Tropic.Step.zero q8
                         have q40 := fun (q37 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q38 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q8
                           (Slot.t s) true q37)
                         have q43 := fun (q41 : Tropic.Good q8 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q38 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q8 q15 true q41)
                         have q44 := Tropic.Step.prod_nz q8 (Slot.t s) q15 q16 rfl q40 q43
                         have q45 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q33 4 (Slot.t s) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 6 q16 33 rfl rfl) rfl q44
                         have q49 := fun (q47 : Tropic.Good q8 false false q18) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q38 q17) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q17 q18 rfl _ _)
                           (@Tropic.Step.of_zero q8 q18 _ q47))
                         have q50 := Tropic.Step.prod_nz _ q16 _ q19 (Tropic.Op.divRow q8 q16 q17) q44 q49
                         have q51 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q33 6 q16 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 7 q18 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) (Tropic.Op.divRow q8 q16 q17) q50
                         have q52 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                         have q56 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q35 _ q20 (@Tropic.Mag.leftMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)))
                         have q57 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q56)
                         have q59 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 9 _ 33 rfl rfl) (@Tropic.Mag.rightMark q8 q35 _ q20 (@Tropic.Mag.leftMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)))
                         have q63 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q20 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                         let q64 := Tropic.Step.two q8
                         have q65 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 9 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q20) (Tropic.Step.cmp_z _ _ _ _ q63)
                           (Tropic.Mag.twoMark q8 q35)
                         have q67 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q33 22 2 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.Op.castRow q8 2)
                         have q68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q33 _ (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 23 _ 33 rfl rfl) q15 _ (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) q11 _
                           (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) (@Tropic.Op.subRow q8 q11 q15))) 2
                         have q69 := Tropic.spot_intro q8 q33 25 (Scale.v ⊥) 33 rfl rfl
                         have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q33 26 q28 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 11 q21 33 rfl rfl) _ _ q69 (Tropic.Op.subRow q8 (Scale.v ⊥) q21)
                         have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q33 _ (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 24 _ 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 22 2 33 rfl rfl) _ _
                           (@Tropic.spot_intro q8 q33 25 _ 33 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q70
                         have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q68) _ q71
                         have q75 := fun (q73 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q15)) => @Iff.mp (q15 < 1) _ (Tropic.Op.ltNot q8 q15 q11) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q11 q15)
                           (@Tropic.Step.sign_cover q8 _ q73))
                         have q76 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q8 q33 23 _ 33 rfl rfl) (Classical.byContradiction q75)
                         have q77 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 23)) q76 2
                         have q78 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q72) _ q77
                         have q79 := Tropic.spot_intro q8 q33 24 (Tropic.Op.sub q8 (Scale.v ⊥) 2) 33 rfl rfl
                         have q80 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ _) Scale.v_bot)
                         have q82 := @Iff.mp _ (Tropic.Good q8 false false q28) (Tropic.Op.eqSub q8 (Scale.v ⊥) q21) rfl
                         have q83 := Tropic.Lin.ofGood q8 q33 true q15 true q28 (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.spot_intro q8 q33 26 q28 33 rfl rfl) (Tropic.Step.of_zero _ _ true q82)
                         have q87 := fun (q66 : ¬Tropic.Promo q8 true q15 q21) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q33 11 q21 33 rfl rfl) q66 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 33 11))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26))) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 24))
                           (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q79 q80) _ q84 :); (Tropic.Lin.finish q8 q33 true q15 true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                    (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23))
                                                                                    (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Pack.spot (Nat.pow 33 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 25)))))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 33 25)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 23)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 24)) (Tropic.Pack.plus
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26)))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q85) 1
                                                                                    (@Tropic.checked q8 q33 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q38 q15) (HB.ell_pos (Slot.I s))) :)
                         have q88 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87)
                         have q89 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 11 q21 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                           (Tropic.Step.cmp_link _ q64 _ _ q88 q43) (Tropic.Mag.twoMark q8 q35)
                         have q90 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 11 q21 33 rfl rfl) q88 q43 (Tropic.Mag.twoMark q8 q35)
                         have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q65 2) _ (Tropic.Mag.plus _ _ _ _ q89 _ q90)
                         have q92 := Tropic.spot_intro q8 q33 3 (Slot.nu s) 33 rfl rfl
                         have q94 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q8 q33 _ (@Tropic.Lin.radd q8 q33 q22 _ (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) _ _ q92
                           (@Tropic.Op.subRow q8 _ q19)))
                         have q97 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 29 _ 33 rfl rfl) (@Tropic.Mag.rightMark q8 q35 _ q13 q56)
                         have q99 := Tropic.Lin.rzPlus _ _ _ q67 _ (@Tropic.Lin.rzPlus q8 q33 _ q68 _ (@Tropic.Lin.radd q8 q33 q29 _ (@Tropic.spot_intro q8 q33 31 q29 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q33 30 q13 33 rfl rfl) _ _
                           (Tropic.spot_intro q8 q33 22 2 33 rfl rfl) (@Tropic.Op.subRow q8 _ q13)))
                         have q102 := @Iff.mp _ (Tropic.Good q8 true true q29) (Tropic.Op.leSub q8 2 q13) (@Scale.two_le _)
                         have q103 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q8 q33 31 q29 33 rfl rfl) q102
                         have q104 := Tropic.Lin.plus q8 q33 true q15 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 23)) 2) q77 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))) q103
                         have q106 := fun (q98 : ¬Tropic.Promo q8 true q15 q13) => have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q33 30 q13 33 rfl rfl) q98 :); have q101 := (Tropic.Lin.plus _ _ _ _ _
                           (Tropic.Lin.ofZero _ _ true q15 _ q99) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) q100 :);
                           (Tropic.Lin.finish q8 q33 true q15 true (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.spot (Nat.pow 33 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 31))
                              (Tropic.Pack.spot (Nat.pow 33 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 33 23)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q104) 1 (@Tropic.checked q8 q33 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q38 q15) (HB.ell_pos
                           (Slot.I s))) :)
                         have q107 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106)
                         have q108 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 30 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 29 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q13) (Tropic.Step.cmp_link _ q64 _ _ q107 q43)
                           (Tropic.Mag.twoMark q8 q35)
                         have q116 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
                         have q117 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q20)) (Tropic.Op.leSub q8 (Slot.t s) q20) q116
                         have q118 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q8 q33 27 _ 33 rfl rfl) q117
                         have q122 := fun (q114 : ¬Tropic.Promo q8 true (Slot.t s) q20) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) q114 :); have q119 := (Tropic.Lin.plus _ _ _ _
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q33 _ _ _
                           (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 27 _ 33 rfl rfl) q20 _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 4 (Slot.t s) 33 rfl rfl)
                           (@Tropic.Op.subRow q8 _ q20))) _ q119 :); (Tropic.Lin.finish q8 q33 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q8 q33 4 (Slot.t s) 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 27)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))))) q120 0 (@Tropic.checked q8 q33 _ 33 rfl rfl) (@Iff.mp _ _
                           (Tropic.Op.ltNot q8 q38 (Slot.t s)) (Slot.t_pos s)) :)
                         have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
                         have q124 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 4 (Slot.t s) 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) q123 q40 (Tropic.Mag.twoMark q8 q35)
                         have q127 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
                         have q128 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q18 q20)) (Tropic.Op.leSub q8 q18 q20) q127
                         have q129 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q8 q33 28 _ 33 rfl rfl) q128
                         have q134 := fun (q132 : Tropic.Good q8 true true q18) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q38 q17) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                           (@Tropic.Step.inv_good q8 q17 q18 rfl _ _) q132)
                         have q136 := fun (q125 : ¬Tropic.Cmp q8 q64 q18 q20) => have q126 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) q125 :); have q130 := (Tropic.Lin.plus _ _ _ _
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) q126 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q33 _ q18 _
                           (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 28 _ 33 rfl rfl) q20 _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) q18 _ (Tropic.spot_intro q8 q33 7 q18 33 rfl rfl)
                           (@Tropic.Op.subRow q8 q18 q20))) _ q130 :); (Tropic.Lin.finish q8 q33 true q18 true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q8 q33 7 q18 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))))) q131 0 (@Tropic.checked q8 q33 _ 33 rfl rfl) q134 :)
                         have q137 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q33 7 q18 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 10 q20 33 rfl rfl) (Classical.byContradiction q136) q49 (Tropic.Mag.twoMark q8 q35)
                         have q142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q33 13 q10 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) (And.left q6) (Tropic.Step.cmp_z _ _ _ _ q12)
                           (@Tropic.Mag.rightMark q8 q35 _ q13 q56)
                         have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 13 q10 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q14 _ q142
                           (@Tropic.checked q8 q33 _ 33 rfl rfl)
                         have q144 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q35 _ q20 (@Tropic.Mag.leftMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)))
                         have q145 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 15 _ 33 rfl rfl) q144
                         have q146 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q23 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))
                         have q147 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 14 q23 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 15 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q23) (Tropic.Step.cmp_z _ _ _ _ q146)
                           (Tropic.Mag.twoMark q8 q35)
                         have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ (Tropic.Mag.plus _ _ _ _ q145 _ q147)
                         have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 14 q23 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q6))) q14 _ q148
                           (@Tropic.checked q8 q33 _ 33 rfl rfl)
                         have q151 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q56)
                         have q152 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 17 _ 33 rfl rfl) q151
                         have q153 := @Iff.mp _ (¬Tropic.Cmp q8 q23 q24 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))
                         have q154 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 16 q24 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 17 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q24) (Tropic.Step.cmp_z _ _ _ _ q153)
                           (Tropic.Mag.twoMark q8 q35)
                         have q155 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ (Tropic.Mag.plus _ _ _ _ q152 _ q154)
                         have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 16 q24 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q6))) q14 _ q155
                           (@Tropic.checked q8 q33 _ 33 rfl rfl)
                         have q157 := @Iff.mp _ (¬Tropic.Cmp q8 q20 q25 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                         have q158 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q33 19 _ 33 rfl rfl) (@Tropic.Mag.rightMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35))
                         have q159 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q25 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                         have q160 := Tropic.Mag.weak _ _ _ q64 _ _ (Tropic.spot_intro q8 q33 18 q25 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 19 _ 33 rfl rfl) (Tropic.Step.cost_lb q8 q25) (Tropic.Step.cmp_z _ _ _ _ q159)
                           (Tropic.Mag.twoMark q8 q35)
                         have q161 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ (Tropic.Mag.plus _ _ _ _ q158 _ q160)
                         have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 18 q25 33 rfl rfl) q157 q14 _ q161 (@Tropic.checked q8 q33 _ 33 rfl rfl)
                         have q164 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q26 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                         have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q34) _ (@Tropic.Mag.plus q8 q33 q35 _ (@Tropic.Mag.marked q8 q33 q35 q26 _ (@Tropic.spot_intro q8 q33 21 _ 33 rfl rfl) q57) _
                           (@Tropic.Mag.weak q8 q33 q35 q64 q26 _ (Tropic.spot_intro q8 q33 20 q26 33 rfl rfl) _ _ (@Tropic.spot_intro q8 q33 21 _ 33 rfl rfl) (@Tropic.Step.cost_lb q8 q26) (@Tropic.Step.cmp_z q8 q25 q26 q11 q164)
                           (Tropic.Mag.twoMark q8 q35)))
                         have q166 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 20 q26 33 rfl rfl) q164 q14 _ q165 (@Tropic.checked q8 q33 _ 33 rfl rfl)
                         have q176 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzPlus q8 q33 _ (@Tropic.Lin.radd q8 q33 q31 _ (@Tropic.spot_intro q8 q33 32 q31 33 rfl rfl) _ _ q92 q30 _ (@Tropic.spot_intro q8 q33 33 q30 33 rfl rfl)
                           (@Tropic.Op.subRow q8 q30 _)) _ (@Tropic.Lin.radd q8 q33 q22 _ (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) q19 _ (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) _ _ q92 (@Tropic.Op.subRow q8 _ q19)))
                         have q180 := fun (q178 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q38 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q178)
                         have q183 := fun (q181 : ¬Tropic.Good q8 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q8 true true q15) (Tropic.Op.ltNot q8 q38 q15) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q181)
                         have q184 := Tropic.Step.prod_sign q8 (Slot.t s) q15 q16 rfl false false (Classical.byContradiction q180) (Classical.byContradiction q183)
                         let q185 := Tropic.Op.inv q8 q32
                         have q187 := Tropic.Lin.ofZero _ _ true q32 _ (@Tropic.Lin.rzNeg q8 q33 _ (@Tropic.Lin.radd q8 q33 _ _ (@Tropic.spot_intro q8 q33 34 _ 33 rfl rfl) q17 _ (@Tropic.spot_intro q8 q33 35 q17 33 rfl rfl) q32 _
                           (Tropic.spot_intro q8 q33 36 q32 33 rfl rfl) (@Tropic.Op.subRow q8 q32 q17)))
                         have q190 := fun (q188 : ¬Tropic.Good q8 true false q18) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q38 q17) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                           (@Tropic.Step.inv_good q8 q17 q18 rfl _ _) (@Tropic.Step.sign_cover q8 q18 q188))
                         have q191 := Iff.mp (Tropic.Step.inv_good q8 q17 q18 rfl true false) (Classical.byContradiction q190)
                         have q192 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q8 q33 35 q17 33 rfl rfl) q191
                         have q195 := fun (q193 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q32 q17)) => Iff.mp (Tropic.Op.ltNot q8 q17 q32) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q32 q17)
                           (@Tropic.Step.sign_cover q8 _ q193))
                         have q196 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro q8 q33 34 _ 33 rfl rfl) (Classical.byContradiction q195)
                         have q197 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 35)) q192 (Tropic.Pack.spot (Nat.pow 33 34)) q196
                         have q199 := fun (q186 : ¬Tropic.Good q8 true false q32) => Tropic.Lin.finish q8 q33 true q32 false (Tropic.Pack.spot (Nat.pow 33 36)) (Tropic.spot_intro q8 q33 36 q32 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 34)) (Tropic.Pack.spot (Nat.pow 33 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))))) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 33 35)) (Tropic.Pack.spot (Nat.pow 33 34)))) (Tropic.Lin.plus _ _ _ _ _ q187 _ q197) 0 (@Tropic.checked q8 q33 _ 33 rfl rfl) q186
                         have q200 := Iff.mpr (Tropic.Step.inv_good q8 q32 q185 rfl true false) (Classical.byContradiction q199)
                         have q201 := Tropic.Step.prod_sign q8 q16 q185 q30 (Tropic.Op.divRow q8 q16 q32) false false q184 q200
                         have q202 := fun (q177 : Tropic.Promo q8 false q22 q30) => Tropic.Step.promo_sign _ _ _ _ q177 q201
                         have q203 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q33 33 q30 33 rfl rfl) q202
                         have q204 := Tropic.Lin.plus _ _ _ _ _ q176 (Tropic.Pack.spot (Nat.pow 33 33)) q203
                         have q205 := @Iff.mp _ (Tropic.Good q8 true true q31) (Tropic.Op.leSub q8 q30 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                         have q206 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q8 q33 32 q31 33 rfl rfl) q205
                         have q219 := Tropic.checked q8 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))))
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 33 12))))))))) 33 rfl rfl
                         have q224 := fun (q1 : ¬Scale.Mod q4 q5) => have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q33 q35 _ (@Tropic.Mag.ofMul q8 q33 x _ (@Tropic.spot_intro q8 q33 2 x 33 rfl rfl) _ _
                           (@Tropic.spot_intro q8 q33 3 _ 33 rfl rfl) q5 _ (@Tropic.spot_intro q8 q33 1 q5 33 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q24 q5 q11 q1))) _ (Tropic.Mag.ofUnit _ _ q35 _ q45) :); have q55 := (fun
                           (q53 : Tropic.Good q8 false false x) => have q54 := (Tropic.Step.prod_left q8 x (Slot.nu s) q5 rfl q53 :); (Tropic.Step.cmp_z q8 q24 q5 q11 q1 q54 :) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q8 q33 2 x 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) q52 q55 q57 :); have q60 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.times _ _ _ _ q59 2) :);
                           have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q51) _ q60 :); have q62 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q46) _ q61 :); have q96 := (Tropic.Mag.plus _ _ _ _
                           (@Tropic.Mag.ofUnit q8 q33 q35 _ (@Tropic.Mag.ofMul q8 q33 x _ (Tropic.spot_intro q8 q33 2 x 33 rfl rfl) _ _ q92 q5 _ (Tropic.spot_intro q8 q33 1 q5 33 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q24 q5 q11 q1))) _
                           (@Tropic.Mag.plus q8 q33 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q45) _ (Tropic.Mag.ofUnit _ _ q35 _ q51)) :); have q109 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q97 _ q108) :); have q112 := (fun
                           (q110 : Tropic.Good q8 false false (Slot.nu s)) => have q111 := (Tropic.Step.prod_right q8 x (Slot.nu s) q5 rfl q110 :); (Tropic.Step.cmp_z q8 q24 q5 q11 q1 q111 :) :); have q168 := (fun (q95 : Tropic.Cmp q8 q64
                           (Slot.nu s) q19) => have q113 := (Tropic.Mag.weak _ _ _ _ _ _ q92 _ _ (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) q95 q112 (Tropic.Mag.twoMark q8 q35) :); have q138 := (Tropic.Mag.plus _ _ _ _ q113 _
                           (Tropic.Mag.plus _ _ _ _ q124 _ q137) :); have q139 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q33 q35 _ (Tropic.Mag.times _ _ _ _ q59 2) _ (@Tropic.Mag.plus q8 q33 q35 _ (Tropic.Mag.times _ _ _ _ q65 2) _
                           (@Tropic.Mag.weak q8 q33 q35 q64 q15 _ (Tropic.spot_intro q8 q33 5 q15 33 rfl rfl) q13 _ (Tropic.spot_intro q8 q33 30 q13 33 rfl rfl) q107 q43 (Tropic.Mag.twoMark q8 q35)))) _ q138 :);
                           have q140 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q96 _ q109) _ q139 :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _
                           (Tropic.spot_intro q8 q33 1 q5 33 rfl rfl) q1 q14 _ q140 (@Tropic.checked q8 q33 _ 33 rfl rfl) :); have q150 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q141 q143) q149 :);
                           have q163 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q156) q162 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q163 q166) :) :); have q169 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                           (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) q168 :); have q173 := (fun (q93 : ¬Tropic.Cmp q8 q64 (Slot.nu s) q22) => have q170 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                           (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) q93 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) q169 (Tropic.Pack.spot (Nat.pow 33 12)) q170 :); (Tropic.Lin.finish q8 q33 false
                           (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 33 3)) q92 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 8)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q171) 0
                           (@Tropic.checked q8 q33 _ 33 rfl rfl) q112 :) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _ q92 _ _ (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) (Classical.byContradiction q173) q112
                           (Tropic.Mag.twoMark q8 q35) :); have q212 := (fun (q209 : Tropic.Good q8 true false q22) => have q210 := (Tropic.Step.sign_zero _ _ q209 (@Iff.mp _ _ (@Tropic.Op.leSub q8 _ q19) (@And.right _ _
                           (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) q112 q210 :) :); have q214 := (fun (q175 : ¬Tropic.Cmp q8 q64 q22 q19) =>
                           have q207 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) q175 :); have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32))) q206
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q207 :); (Tropic.Lin.finish q8 q33 true q22 false (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 33))))
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))) (Tropic.Pack.spot (Nat.pow 33 33)))
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Lin.plus _ _ _ _ _ q204 _ q208) 0
                           (@Tropic.checked q8 q33 _ 33 rfl rfl) q212 :) :); have q215 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) q112 :); have q216 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q8 q33 12 q22 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 8 q19 33 rfl rfl) (Classical.byContradiction q214) q215 (Tropic.Mag.twoMark q8 q35) :); have q217 := (Tropic.Mag.plus _ _ _ _
                           (Tropic.Mag.plus _ _ _ _ q174 _ q124) _ (Tropic.Mag.plus _ _ _ _ q137 _ q216) :); have q218 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q91 _ q217) :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q8 q33 0 q11 33 rfl rfl) _ _ (Tropic.spot_intro q8 q33 1 q5 33 rfl rfl) q1 q14 _ q218 q219 :); have q221 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q220 q143) q149 :);
                           have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q221 q156) q162 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q222 q166) :)
                         exact Classical.byContradiction q224)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := z.toParams
                                                                     let q3 := q2.toSettings
                                                                     let q4 := q3.G
                                                                     let q5 := q2.toAmbient
                                                                     let q6 := q5.K0
                                                                     let q7 := q6 * Slot.self s
                                                                     have q8 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                     let q11 := Scale.v q3.u
                                                                     let q12 := q3.bar
                                                                     let q13 := Tropic.Step.one q10
                                                                     have q14 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                     let q15 := Scale.v q3.r
                                                                     have q16 := Tropic.Step.cmp_link q10 q15 q12 q13 (And.left q8) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                     let q19 := Scale.v q4
                                                                     have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     let q22 := Slot.t s * 2
                                                                     let q23 := HB.a (Slot.I s)
                                                                     let q24 := Tropic.Op.inv q10 q23
                                                                     let q25 := q22 / Slot.a s
                                                                     let q26 := Slot.t s * q25
                                                                     let q27 := Params.slotCap q2
                                                                     let q28 := Slot.t s * Slot.nu s
                                                                     let q29 := q28 / 2
                                                                     let q30 := Tropic.Op.sub q10 q29 (Slot.self s)
                                                                     let q31 := Params.floorWide q2
                                                                     let q32 := Scale.v (Params.d q2)
                                                                     let q33 := Scale.v q3.h
                                                                     let q34 := Tropic.Op.sub q10 (Slot.self s) q26
                                                                     let q35 := HB.ell (Slot.I s)
                                                                     let q36 := Slot.t s * Slot.ell s
                                                                     let q37 := Slot.mu s / Slot.a s
                                                                     let q38 := Tropic.Op.sub q10 (Slot.nu s) q37
                                                                     let q39 := Slot.mu s / Slot.b s
                                                                     let q40 := Tropic.Op.sub q10 q39 (Slot.nu s)
                                                                     let q41 : (Tropic.Basis q10) := { base := 41, env := Tropic.fork q10 17 (Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h =>
                                                                                                         q7) (Tropic.fork q10 2 (fun h => q6) fun h => Slot.self s)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q22) fun h => q24)
                                                                                                         (Tropic.fork q10 6 (fun h => q25) (Tropic.fork q10 7 (fun h => Slot.t s) fun h => q26)))) (Tropic.fork q10 12 (Tropic.fork q10 10
                                                                                                         (Tropic.fork q10 9 (fun h => Tropic.Step.cost q10 q27) fun h => q27) (Tropic.fork q10 11 (fun h => q30) fun h => q31))
                                                                                                         (Tropic.fork q10 14 (Tropic.fork q10 13 (fun h => Tropic.Step.cost q10 q31) fun h => q32) (Tropic.fork q10 15 (fun h =>
                                                                                                         Tropic.Step.cost q10 q32) (Tropic.fork q10 16 (fun h => q12) fun h => q33))))) (Tropic.fork q10 26 (Tropic.fork q10 21
                                                                       (Tropic.fork q10 19 (Tropic.fork q10 18 (fun h => Tropic.Step.cost q10 q33) fun h => q19) (Tropic.fork q10 20 (fun h => Tropic.Step.cost q10 q19) fun h => q29))
                                                                       (Tropic.fork q10 23 (Tropic.fork q10 22 (fun h => q28) fun h => q34) (Tropic.fork q10 24 (fun h => Slot.nu s) (Tropic.fork q10 25 (fun h => q35) fun h => q36))))
                                                                       (Tropic.fork q10 31 (Tropic.fork q10 28 (Tropic.fork q10 27 (fun h => q37) fun h => Tropic.Op.sub q10 (Slot.t s) q27) (Tropic.fork q10 29 (fun h =>
                                                                       Tropic.Op.sub q10 q24 q27) (Tropic.fork q10 30 (fun h => Tropic.Op.sub q10 q13 q35) fun h => q38))) (Tropic.fork q10 33 (Tropic.fork q10 32 (fun h => q40) fun h => q39)
                                                                       (Tropic.fork q10 34 (fun h => Tropic.Op.sub q10 (HB.b (Slot.I s)) q23) (Tropic.fork q10 35 (fun h => q23) fun h => HB.b (Slot.I s)))))) }
                                                                     have q42 := @And.right (1 ≤ q6) (Grow 2 q6 1) (Ambient.bound_K0 q5)
                                                                     let q43 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q19 q27) q31) q32) q15) q33
                                                                     let q44 := Tropic.Step.two q10
                                                                     have q49 := Tropic.Op.flipMul q10 q28 (Tropic.Op.inv q10 2) q29 (Tropic.Op.divRow q10 q28 2)
                                                                     have q50 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                                                     have q51 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q41 21 q29 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 22 q28 41 rfl rfl) _ _
                                                                       (Tropic.Op.scaleMul _ _ _ _ _ _ q49 q50)
                                                                     have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q41 _ (@Tropic.Lin.radd q10 q41 q30 _ (Tropic.spot_intro q10 q41 11 q30 41 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q10 q41 3 _ 41 rfl rfl) q29 _ (Tropic.spot_intro q10 q41 21 q29 41 rfl rfl) (@Tropic.Op.subRow q10 q29 _)) 2) _ (@Tropic.Lin.rzTimes q10 q41 _
                                                                       (@Tropic.Lin.radd q10 q41 q34 _ (@Tropic.spot_intro q10 q41 23 q34 41 rfl rfl) q26 _ (@Tropic.spot_intro q10 q41 8 q26 41 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q10 q41 3 _ 41 rfl rfl) (@Tropic.Op.subRow q10 _ q26)) 2)
                                                                     have q53 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
                                                                     have q55 := Tropic.spot_intro q10 q41 3 (Slot.self s) 41 rfl rfl
                                                                     have q57 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl)
                                                                     have q58 := Tropic.Mag.ofUnit _ _ q43 _ (Tropic.Mag.negUnit _ _ _ q57)
                                                                     have q59 := Tropic.spot_intro q10 q41 7 (Slot.t s) 41 rfl rfl
                                                                     have q60 := Tropic.spot_intro q10 q41 24 (Slot.nu s) 41 rfl rfl
                                                                     let q66 := Tropic.Step.zero q10
                                                                     have q68 := fun (q65 : Tropic.Good q10 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q66 (Slot.t s))
                                                                       (Slot.t_pos s) (Tropic.Step.of_zero q10 (Slot.t s) true q65)
                                                                     have q71 := fun (q69 : Tropic.Good q10 false false q35) => @Iff.mp (0 < q35) (¬Tropic.Good q10 true true q35) (Tropic.Op.ltNot q10 q66 q35) (HB.ell_pos (Slot.I s))
                                                                       (Tropic.Step.of_zero q10 q35 true q69)
                                                                     have q72 := Tropic.Step.prod_nz q10 (Slot.t s) q35 q36 rfl q68 q71
                                                                     have q73 := Tropic.Mag.ofMul _ _ _ _ q59 _ _ (Tropic.spot_intro q10 q41 25 q35 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 26 q36 41 rfl rfl) rfl q72
                                                                     have q77 := fun (q75 : Tropic.Good q10 false false q24) => @Iff.mp (0 < q23) (¬Tropic.Good q10 true true q23) (Tropic.Op.ltNot q10 q66 q23) (HB.a_pos (Slot.I s))
                                                                       (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q23 q24 rfl _ _) (@Tropic.Step.of_zero q10 q24 _ q75))
                                                                     have q78 := Tropic.Step.prod_nz _ q36 _ q37 (Tropic.Op.divRow q10 q36 q23) q72 q77
                                                                     have q79 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q41 26 q36 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 5 q24 41 rfl rfl) _ _
                                                                       (Tropic.spot_intro q10 q41 27 q37 41 rfl rfl) (Tropic.Op.divRow q10 q36 q23) q78
                                                                     have q80 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q43 _ q15 (@Tropic.Mag.leftMark q10 q43 _ q33 (@Tropic.Mag.rootMark q10 q43)))
                                                                     have q81 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q80)
                                                                     have q82 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q41 9 _ 41 rfl rfl) q81
                                                                     have q83 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q79) _ (Tropic.Mag.times _ _ _ _ q82 3)
                                                                     have q85 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q27 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                     have q86 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q41 9 _ 41 rfl rfl) (Tropic.Step.cost_lb q10 q27)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q85) (Tropic.Mag.twoMark q10 q43)
                                                                     have q89 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q10 q41 _ (@Tropic.Lin.radd q10 q41 q38 _ (Tropic.spot_intro q10 q41 31 q38 41 rfl rfl) q37 _
                                                                       (Tropic.spot_intro q10 q41 27 q37 41 rfl rfl) _ _ q60 (@Tropic.Op.subRow q10 _ q37)))
                                                                     have q97 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
                                                                     have q98 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (Slot.t s) q27)) (Tropic.Op.leSub q10 (Slot.t s) q27) q97
                                                                     have q99 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q10 q41 28 _ 41 rfl rfl) q98
                                                                     have q103 := fun (q95 : ¬Tropic.Promo q10 true (Slot.t s) q27) => have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl) q95 :);
                                                                       have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 28))) q99 :);
                                                                       have q101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q41 _ _ _ (@Tropic.Lin.radd q10 q41 _ _ (@Tropic.spot_intro q10 q41 28 _ 41 rfl rfl) q27 _
                                                                       (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl) _ _ q59 (@Tropic.Op.subRow q10 _ q27))) _ q100 :);
                                                                       (Tropic.Lin.finish q10 q41 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 41 7)) q59 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 41 28)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 28))))) q101 0 (@Tropic.checked q10 q41 _ 41 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q66
                                                                       (Slot.t s)) (Slot.t_pos s)) :)
                                                                     have q104 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103)
                                                                     have q105 := Tropic.Mag.weak _ _ _ q44 _ _ q59 _ _ (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl) q104 q68 (Tropic.Mag.twoMark q10 q43)
                                                                     have q109 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
                                                                     have q110 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q24 q27)) (Tropic.Op.leSub q10 q24 q27) q109
                                                                     have q111 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q10 q41 29 _ 41 rfl rfl) q110
                                                                     have q116 := fun (q114 : Tropic.Good q10 true true q24) => @Iff.mp (0 < q23) (¬Tropic.Good q10 true true q23) (Tropic.Op.ltNot q10 q66 q23) (HB.a_pos (Slot.I s))
                                                                       (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q23 q24 rfl _ _) q114)
                                                                     have q118 := fun (q107 : ¬Tropic.Cmp q10 q44 q24 q27) => have q108 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl) q107 :);
                                                                       have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 29))) q111 :);
                                                                       have q113 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q41 _ q24 _ (@Tropic.Lin.radd q10 q41 _ _ (@Tropic.spot_intro q10 q41 29 _ 41 rfl rfl) q27 _
                                                                       (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl) q24 _ (Tropic.spot_intro q10 q41 5 q24 41 rfl rfl) (@Tropic.Op.subRow q10 q24 q27))) _ q112 :);
                                                                       (Tropic.Lin.finish q10 q41 true q24 true (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.spot_intro q10 q41 5 q24 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 29)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 29))))) q113 0 (@Tropic.checked q10 q41 _ 41 rfl rfl) q116 :)
                                                                     have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q41 5 q24 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl)
                                                                       (Classical.byContradiction q118) q77 (Tropic.Mag.twoMark q10 q43)
                                                                     have q121 := Tropic.Lin.ofZero _ _ true q35 _ (@Tropic.Lin.rzNeg q10 q41 _ (@Tropic.Lin.radd q10 q41 _ _ (@Tropic.spot_intro q10 q41 30 _ 41 rfl rfl) q35 _
                                                                       (Tropic.spot_intro q10 q41 25 q35 41 rfl rfl) q13 _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) (@Tropic.Op.subRow q10 q13 q35)))
                                                                     have q125 := fun (q123 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q13 q35)) => @Iff.mp (q35 < 1) _ (Tropic.Op.ltNot q10 q35 q13) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                       (@Tropic.Op.leSub q10 q13 q35) (@Tropic.Step.sign_cover q10 _ q123))
                                                                     have q126 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (@Tropic.spot_intro q10 q41 30 _ 41 rfl rfl) (Classical.byContradiction q125)
                                                                     have q129 := fun (q120 : ¬Tropic.Cmp q10 q44 q35 q13) => have q122 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) q120 :);
                                                                       have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) q122 (Tropic.Pack.spot (Nat.pow 41 30)) q126 :);
                                                                       (Tropic.Lin.finish q10 q41 true q35 true (Tropic.Pack.spot (Nat.pow 41 25)) (Tropic.spot_intro q10 q41 25 q35 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 30)) (Tropic.Pack.spot (Nat.pow 41 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.spot (Nat.pow 41 30)))) (Tropic.Lin.plus _ _ _ _ _ q121 _ q127) 0
                                                                          (@Tropic.checked q10 q41 _ 41 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q66 q35) (HB.ell_pos (Slot.I s))) :)
                                                                     have q130 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q41 25 q35 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl)
                                                                       (Classical.byContradiction q129) q71 (Tropic.Mag.twoMark q10 q43)
                                                                     have q135 := @Iff.mp _ (¬Tropic.Cmp q10 q27 q31 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                     have q136 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q41 13 _ 41 rfl rfl) (@Tropic.Mag.rightMark q10 q43 _ q31 q80)
                                                                     have q137 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q31 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                     have q138 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q10 q41 12 q31 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q41 13 _ 41 rfl rfl) (Tropic.Step.cost_lb q10 q31)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q137) (Tropic.Mag.twoMark q10 q43)
                                                                     have q139 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q57) _ (Tropic.Mag.plus _ _ _ _ q136 _ q138)
                                                                     have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 12 q31 41 rfl rfl) q135 q16 _ q139
                                                                       (@Tropic.checked q10 q41 _ 41 rfl rfl)
                                                                     have q141 := @Iff.mp _ (¬Tropic.Cmp q10 q31 q32 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                     have q142 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 q43 _ q15 (@Tropic.Mag.leftMark q10 q43 _ q33 (@Tropic.Mag.rootMark q10 q43)))
                                                                     have q143 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q41 15 _ 41 rfl rfl) q142
                                                                     have q144 := Tropic.Mag.plus _ _ _ _ q143 _ (@Tropic.Mag.weak q10 q41 q43 q44 q32 _ (Tropic.spot_intro q10 q41 14 q32 41 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q10 q41 15 _ 41 rfl rfl) (@Tropic.Step.cost_lb q10 q32) (@Tropic.Step.cmp_z q10 q31 q32 q13 q141) (Tropic.Mag.twoMark q10 q43))
                                                                     have q145 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q57) _ q144
                                                                     have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 14 q32 41 rfl rfl) q141 q16 _ q145
                                                                       (@Tropic.checked q10 q41 _ 41 rfl rfl)
                                                                     have q148 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q41 16 q12 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) (And.left q8)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q10 q43 _ q15 (@Tropic.Mag.leftMark q10 q43 _ q33 (@Tropic.Mag.rootMark q10 q43)))
                                                                     have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 16 q12 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.right _ _ (@Params.gaps_d q2))) q16 _ q148 (@Tropic.checked q10 q41 _ 41 rfl rfl)
                                                                     have q150 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q41 18 _ 41 rfl rfl) (@Tropic.Mag.rightMark q10 q43 _ q33 (@Tropic.Mag.rootMark q10 q43))
                                                                     have q151 := @Iff.mp _ (¬Tropic.Cmp q10 q15 q33 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q8))
                                                                     have q152 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q10 q41 17 q33 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q41 18 _ 41 rfl rfl) (Tropic.Step.cost_lb q10 q33)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q151) (Tropic.Mag.twoMark q10 q43)
                                                                     have q153 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q57) _ (Tropic.Mag.plus _ _ _ _ q150 _ q152)
                                                                     have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 17 q33 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.left _ _ (@And.right _ _ q8))) q16 _ q153 (@Tropic.checked q10 q41 _ 41 rfl rfl)
                                                                     have q156 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q80)
                                                                     have q157 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q41 20 _ 41 rfl rfl) q156
                                                                     have q158 := @Iff.mp _ (¬Tropic.Cmp q10 q33 q19 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q8))
                                                                     have q159 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q10 q41 19 q19 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q41 20 _ 41 rfl rfl) (Tropic.Step.cost_lb q10 q19)
                                                                       (Tropic.Step.cmp_z _ _ _ _ q158) (Tropic.Mag.twoMark q10 q43)
                                                                     have q160 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q57) _ (Tropic.Mag.plus _ _ _ _ q157 _ q159)
                                                                     have q161 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 19 q19 41 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.right _ _ (@And.right _ _ q8))) q16 _ q160 (@Tropic.checked q10 q41 _ 41 rfl rfl)
                                                                     have q172 := Tropic.Lin.ofZero _ _ true q38 _ (@Tropic.Lin.rzPlus q10 q41 _ (@Tropic.Lin.radd q10 q41 q40 _ (@Tropic.spot_intro q10 q41 32 q40 41 rfl rfl) _ _ q60 q39 _
                                                                       (@Tropic.spot_intro q10 q41 33 q39 41 rfl rfl) (@Tropic.Op.subRow q10 q39 _)) _ (@Tropic.Lin.radd q10 q41 q38 _ (Tropic.spot_intro q10 q41 31 q38 41 rfl rfl) q37 _
                                                                       (Tropic.spot_intro q10 q41 27 q37 41 rfl rfl) _ _ q60 (@Tropic.Op.subRow q10 _ q37)))
                                                                     have q176 := fun (q174 : ¬Tropic.Good q10 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q66 (Slot.t s))
                                                                       (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q174)
                                                                     have q179 := fun (q177 : ¬Tropic.Good q10 true false q35) => @Iff.mp (0 < q35) (¬Tropic.Good q10 true true q35) (Tropic.Op.ltNot q10 q66 q35) (HB.ell_pos (Slot.I s))
                                                                       (Tropic.Step.sign_cover _ _ q177)
                                                                     have q180 := Tropic.Step.prod_sign q10 (Slot.t s) q35 q36 rfl false false (Classical.byContradiction q176) (Classical.byContradiction q179)
                                                                     let q182 := Tropic.Op.inv q10 (HB.b (Slot.I s))
                                                                     have q183 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q10 q41 _ (@Tropic.Lin.radd q10 q41 _ _ (@Tropic.spot_intro q10 q41 34 _ 41 rfl rfl) q23 _
                                                                       (Tropic.spot_intro q10 q41 35 q23 41 rfl rfl) _ _ (@Tropic.spot_intro q10 q41 36 _ 41 rfl rfl) (@Tropic.Op.subRow q10 _ q23)))
                                                                     have q184 := Tropic.spot_intro q10 q41 36 (HB.b (Slot.I s)) 41 rfl rfl
                                                                     have q185 := Tropic.Step.inv_good q10 (HB.b (Slot.I s)) q182 rfl true true
                                                                     have q189 := fun (q187 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 (HB.b (Slot.I s)) q23)) => Iff.mp (Tropic.Op.ltNot q10 q23 (HB.b (Slot.I s))) (HB.lt (Slot.I s))
                                                                       (@Iff.mpr _ _ (@Tropic.Op.leSub q10 _ q23) (@Tropic.Step.sign_cover q10 _ q187))
                                                                     have q190 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q10 q41 34 _ 41 rfl rfl) (Classical.byContradiction q189)
                                                                     have q193 := fun (q181 : ¬Tropic.Good q10 true false q182) => have q186 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q184 (Iff.mp q185 (Tropic.Step.sign_cover _ _ q181)) :);
                                                                       have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 36))) q186 (Tropic.Pack.spot (Nat.pow 41 34)) q190 :);
                                                                       (Tropic.Lin.finish q10 q41 true q23 true (Tropic.Pack.spot (Nat.pow 41 35)) (Tropic.spot_intro q10 q41 35 q23 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 34)) (Tropic.Pack.spot (Nat.pow 41 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 36)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 36))) (Tropic.Pack.spot (Nat.pow 41 34)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q191) 0
                                                                          (@Tropic.checked q10 q41 _ 41 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q66 q23) (HB.a_pos (Slot.I s))) :)
                                                                     have q194 := Tropic.Step.prod_sign q10 q36 q182 q39 (Tropic.Op.divRow q10 q36 (HB.b (Slot.I s))) false false q180 (Classical.byContradiction q193)
                                                                     have q195 := fun (q173 : Tropic.Promo q10 false q38 q39) => Tropic.Step.promo_sign _ _ _ _ q173 q194
                                                                     have q196 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q41 33 q39 41 rfl rfl) q195
                                                                     have q197 := Tropic.Lin.plus _ _ _ _ _ q172 (Tropic.Pack.spot (Nat.pow 41 33)) q196
                                                                     have q198 := @Iff.mp _ (Tropic.Good q10 true true q40) (Tropic.Op.leSub q10 q39 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                                                     have q199 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q10 q41 32 q40 41 rfl rfl) q198
                                                                     have q218 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q41 _ (@Tropic.Lin.radd q10 q41 q30 _ (Tropic.spot_intro q10 q41 11 q30 41 rfl rfl) _ _ q55 q29 _
                                                                       (Tropic.spot_intro q10 q41 21 q29 41 rfl rfl) (@Tropic.Op.subRow q10 q29 _))) 2
                                                                     have q219 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q41 _ q51) _ q218
                                                                     have q235 := @Iff.mp _ (Tropic.Good q10 true true q34) (Tropic.Op.leSub q10 (Slot.self s) q26) (@And.right _ _ (@Slot.self_bounds s))
                                                                     have q236 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q10 q41 23 q34 41 rfl rfl) q235
                                                                     have q237 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 23))) q236 2
                                                                     have q253 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q10 (Slot.t s) 2 q22 rfl) (Tropic.Op.castRow q10 2)
                                                                     have q254 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q41 4 q22 41 rfl rfl) _ _ q59 _ _ q253
                                                                     have q255 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q254) _ (@Tropic.Lin.rzTimes q10 q41 _ (@Tropic.Lin.radd q10 q41 _ _
                                                                       (@Tropic.spot_intro q10 q41 28 _ 41 rfl rfl) q27 _ (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl) _ _ q59 (@Tropic.Op.subRow q10 _ q27)) 2)
                                                                     have q258 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 28))) (@Tropic.Lin.ofGood q10 q41 _ q22 _ _ _
                                                                       (@Tropic.spot_intro q10 q41 28 _ 41 rfl rfl) q98) 2
                                                                     have q263 := fun (q261 : ¬Tropic.Good q10 true false q24) => @Iff.mp (0 < q23) (¬Tropic.Good q10 true true q23) (Tropic.Op.ltNot q10 q66 q23) (HB.a_pos (Slot.I s))
                                                                       (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q23 q24 rfl _ _) (@Tropic.Step.sign_cover q10 q24 q261))
                                                                     have q278 := Tropic.checked q10 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 3)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 41 8)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 41 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 41 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 5)))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))))))) 41 rfl rfl
                                                                     have q283 := fun (q1 : ¬Scale.Mod q4 q7) => have q20 := (fun (q17 : Tropic.Good q10 false false q6) => have q18 := (Tropic.Step.prod_left q10 q6
                                                                       (Slot.self s) q7 rfl q17 :); (Tropic.Step.cmp_z q10 q19 q7 q13 q1 q18 :) :); have q45 := (Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q10 q41 2 q6 41 rfl rfl) _ _
                                                                       (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) q42 q20 (Tropic.Mag.twoMark q10 q43) :); have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _
                                                                       (@Tropic.Mag.ofMul q10 _ q6 _ (@Tropic.spot_intro q10 _ 2 q6 41 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 41 rfl rfl) q7 _
                                                                       (@Tropic.spot_intro q10 _ 1 q7 41 rfl rfl) rfl (@Tropic.Step.cmp_z q10 _ q7 q13 q1))) _ q45 :); have q63 := (fun (q61 : Tropic.Good q10 false false (Slot.self s)) =>
                                                                       have q62 := (Tropic.Step.prod_right q10 q6 (Slot.self s) q7 rfl q61 :); (Tropic.Step.cmp_z q10 q19 q7 q13 q1 q62 :) :); have q216 := (fun (q56 : Tropic.Cmp q10 q44
                                                                       (Slot.self s) q28) => have q64 := (Tropic.Mag.ofMul _ _ _ _ q59 _ _ q60 _ _ (Tropic.spot_intro q10 q41 22 q28 41 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q56 q63) :);
                                                                       have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q64) _ (Tropic.Mag.ofUnit _ _ q43 _ q73) :); have q84 := (Tropic.Mag.plus _ _ _ _
                                                                       (Tropic.Mag.plus _ _ _ _ q58 _ q46) _ (Tropic.Mag.plus _ _ _ _ q74 _ q83) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _
                                                                       (Tropic.spot_intro q10 q41 22 q28 41 rfl rfl) q56 q63 (Tropic.Mag.twoMark q10 q43) :); have q93 := (fun (q91 : Tropic.Good q10 false false (Slot.nu s)) =>
                                                                       have q92 := (Tropic.Step.prod_right q10 (Slot.t s) (Slot.nu s) q28 rfl q91 :); (Tropic.Step.cmp_link _ _ _ _ q56 q63 q92 :) :); have q163 := (fun
                                                                       (q90 : Tropic.Cmp q10 q44 (Slot.nu s) q37) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q10 q41 27 q37 41 rfl rfl) q90 q93
                                                                       (Tropic.Mag.twoMark q10 q43) :); have q106 := (Tropic.Mag.plus _ _ _ _ q94 _ (Tropic.Mag.times _ _ _ _ q105 2) :); have q131 := (Tropic.Mag.plus _ _ _ _ q106 _
                                                                       (Tropic.Mag.plus _ _ _ _ q119 _ q130) :); have q132 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q41 q43 _ (Tropic.Mag.times _ _ _ _ q82 3) _
                                                                       (@Tropic.Mag.plus q10 q41 q43 _ (Tropic.Mag.times _ _ _ _ q86 3) _ q87)) _ q131 :); have q133 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q41 q43 _
                                                                       (Tropic.Mag.plus _ _ _ _ q58 _ q46) _ (@Tropic.Mag.plus q10 q41 q43 _ (Tropic.Mag.ofUnit _ _ q43 _ q64) _ (@Tropic.Mag.plus q10 q41 q43 _
                                                                       (Tropic.Mag.ofUnit _ _ q43 _ q73) _ (Tropic.Mag.ofUnit _ _ q43 _ q79)))) _ q132 :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 1 q7 41 rfl rfl) q1 q16 _ q133 (@Tropic.checked q10 q41 _ 41 rfl rfl) :);
                                                                       have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q134 q140) q146 :); have q155 := (Tropic.Mag.joinOut _ _ _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ q147 q149) q154 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q161) :) :);
                                                                       have q164 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q41 27 q37 41 rfl rfl) q163 :); have q168 := (fun (q88 : ¬Tropic.Cmp q10 q44
                                                                       (Slot.nu s) q38) => have q165 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q41 31 q38 41 rfl rfl) q88 :); have q166 := (Tropic.Lin.plus _ _ _ _
                                                                       (Tropic.Pack.spot (Nat.pow 41 27)) q164 (Tropic.Pack.spot (Nat.pow 41 31)) q165 :); (Tropic.Lin.finish q10 q41 false (Slot.nu s) false (Tropic.Pack.spot
                                                                       (Nat.pow 41 24)) q60 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 31)) (Tropic.Pack.spot (Nat.pow 41 27)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 24))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 27)) (Tropic.Pack.spot (Nat.pow 41 31))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q89 _ q166) 0 (@Tropic.checked q10 q41 _ 41 rfl rfl) q93 :) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ q60 _ _
                                                                       (Tropic.spot_intro q10 q41 31 q38 41 rfl rfl) (Classical.byContradiction q168) q93 (Tropic.Mag.twoMark q10 q43) :); have q170 := (Tropic.Mag.plus _ _ _ _
                                                                       (Tropic.Mag.times _ _ _ _ q86 3) _ (Tropic.Mag.plus _ _ _ _ q87 _ q169) :); have q205 := (fun (q202 : Tropic.Good q10 true false q38) =>
                                                                       have q203 := (Tropic.Step.sign_zero _ _ q202 (@Iff.mp _ _ (@Tropic.Op.leSub q10 _ q37) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _
                                                                       (Classical.byContradiction q168) q93 q203 :) :); have q207 := (fun (q171 : ¬Tropic.Cmp q10 q44 q38 q37) => have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                       (Tropic.spot_intro q10 q41 27 q37 41 rfl rfl) q171 :); have q201 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 32))) q199 (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 41 27))) q200 :); (Tropic.Lin.finish q10 q41 true q38 false (Tropic.Pack.spot (Nat.pow 41 31)) (Tropic.spot_intro q10 q41 31 q38 41 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 32)) (Tropic.Pack.spot (Nat.pow 41 24)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 31)) (Tropic.Pack.spot (Nat.pow 41 27)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 24))))) (Tropic.Pack.spot (Nat.pow 41 33))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 32)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 27))))) (Tropic.Lin.plus _ _ _ _ _ q197 _ q201) 0 (@Tropic.checked q10 q41 _ 41 rfl rfl) q205 :) :);
                                                                       have q208 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q168) q93 :); have q209 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q10 q41 31 q38 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 27 q37 41 rfl rfl) (Classical.byContradiction q207) q208 (Tropic.Mag.twoMark q10 q43) :);
                                                                       have q210 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q41 q43 _ (Tropic.Mag.times _ _ _ _ q105 2) _ q119) _ (Tropic.Mag.plus _ _ _ _ q130 _ q209) :);
                                                                       have q211 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q170 _ q210) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 1 q7 41 rfl rfl) q1 q16 _ q211 (@Tropic.checked q10 q41 _ 41 rfl rfl) :);
                                                                       have q213 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q212 q140) q146 :); have q214 := (Tropic.Mag.joinOut _ _ _ _
                                                                       (Tropic.Mag.joinOut _ _ _ _ q213 q149) q154 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q214 q161) :) :);
                                                                       have q220 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q41 22 q28 41 rfl rfl) q216 :); have q226 := (fun (q217 : ¬Tropic.Cmp q10 q44
                                                                       (Slot.self s) q30) => have q221 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q41 11 q30 41 rfl rfl) q217 :);
                                                                       have q222 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 11)) q221 2 :); have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 41 22))) q220 _ q222 :); have q224 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false (Slot.self s) _ q219) _ q223 :); (Tropic.Lin.finish q10 q41 false
                                                                       (Slot.self s) true (Tropic.Pack.spot (Nat.pow 41 3)) q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 41 21)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 22)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 21))))) 2)) (Tropic.Pack.plus
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 22))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 11)) 2))) q224 1 (@Tropic.checked q10 q41 _ 41 rfl rfl) q63 :) :);
                                                                       have q227 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q226) q63 :); have q230 := (fun (q54 : Tropic.Promo q10 false q30 q28) =>
                                                                       have q228 := (Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q227 :); have q229 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                       (Tropic.spot_intro q10 q41 22 q28 41 rfl rfl) _ _ q55 q216 q228 _ (@Tropic.Mag.plus q10 q41 q44 _ (@Tropic.Mag.weak q10 q41 q44 q44 _ _ q55 q30 _
                                                                       (Tropic.spot_intro q10 q41 11 q30 41 rfl rfl) (Classical.byContradiction q226) q63 (@Tropic.Mag.rootMark q10 q44)) _ (@Tropic.Mag.weak q10 q41 q44 q44 q30 _
                                                                       (Tropic.spot_intro q10 q41 11 q30 41 rfl rfl) q28 _ (Tropic.spot_intro q10 q41 22 q28 41 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q227
                                                                       (@Tropic.Mag.rootMark q10 q44))) (@Tropic.checked q10 q41 _ 41 rfl rfl) :); (Tropic.Mag.finish _ _ q229 :) :); have q231 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                       (Tropic.spot_intro q10 q41 22 q28 41 rfl rfl) q230 :); have q232 := (Tropic.Lin.plus _ _ _ _ _ q53 (Tropic.Pack.spot (Nat.pow 41 22)) q231 :); have q242 := (fun
                                                                       (q239 : Tropic.Good q10 true false q30) => have q240 := (Tropic.Step.sign_zero _ _ q239 (@Iff.mp _ _ (@Tropic.Op.leSub q10 q29 _) (@And.left _ _
                                                                       (@Slot.self_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q226) q63 q240 :) :); have q244 := (fun (q48 : ¬Tropic.Promo q10 true q30 q26) =>
                                                                       have q233 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q41 8 q26 41 rfl rfl) q48 :); have q234 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 41 8))) q233 2 :); have q238 := (Tropic.Lin.plus _ _ _ _ _ q232 _ (Tropic.Lin.plus _ _ _ _ _ q234 _ q237) :);
                                                                       (Tropic.Lin.finish q10 q41 true q30 false (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.spot_intro q10 q41 11 q30 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 21)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 22)) 1)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 41 21)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 23)) (Tropic.Pack.spot (Nat.pow 41 8)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 3)))) 2))) (Tropic.Pack.spot (Nat.pow 41 22))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 41 8))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 23))) 2))) q238 1 (@Tropic.checked q10 q41 _ 41 rfl rfl) q242 :) :);
                                                                       have q245 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q244) :); have q247 := (fun (q47 : Tropic.Good q10 false false q25) =>
                                                                       have q246 := (Tropic.Step.prod_right q10 (Slot.t s) q25 q26 rfl q47 :); (Tropic.Step.cmp_link _ q44 _ _ q245 q227 q246 :) :); have q248 := (Tropic.Mag.ofMul _ _ _ _
                                                                       (Tropic.spot_intro q10 q41 4 q22 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 5 q24 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 6 q25 41 rfl rfl)
                                                                       (Tropic.Op.divRow q10 q22 q23) q247 :); have q249 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q41 q43 _ (@Tropic.Mag.ofMul q10 q41 _ _ q59 q25 _
                                                                       (Tropic.spot_intro q10 q41 6 q25 41 rfl rfl) q26 _ (Tropic.spot_intro q10 q41 8 q26 41 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q44 q30 q26 q245 q227))) _
                                                                       (Tropic.Mag.times _ _ _ _ q82 3) :); have q250 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q248) _ q249 :); have q251 := (Tropic.Mag.weak _ _ _ q44 _ _
                                                                       (Tropic.spot_intro q10 q41 11 q30 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 8 q26 41 rfl rfl) q245 q227 (Tropic.Mag.twoMark q10 q43) :); have q267 := (fun
                                                                       (q260 : Tropic.Good q10 true true q22) => have q264 := (Tropic.Step.prod_sign q10 q22 q24 q25 (Tropic.Op.divRow q10 q22 q23) true false q260
                                                                       (Classical.byContradiction q263) :); have q265 := (Tropic.Step.prod_sign q10 (Slot.t s) q25 q26 rfl false true (Classical.byContradiction q176) q264 :);
                                                                       (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q244) q265 :) :); have q269 := (fun (q252 : ¬Tropic.Cmp q10 q44 q22 q27) =>
                                                                       have q256 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl) q252 :); have q257 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 41 10))) q256 2 :); have q259 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q255) _
                                                                       (Tropic.Lin.plus _ _ _ _ _ q257 _ q258) :); (Tropic.Lin.finish q10 q41 true q22 true (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.spot_intro q10 q41 4 q22 41 rfl rfl)
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                       (Tropic.Pack.spot (Nat.pow 41 7)) 2)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 28)) (Tropic.Pack.spot (Nat.pow 41 10)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))) 2)
                                                                       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 28))) 2))) q259 0 (@Tropic.checked q10 q41 _ 41 rfl rfl) q267 :) :); have q273 := (fun
                                                                       (q270 : Tropic.Good q10 false false q22) => have q271 := (Tropic.Step.prod_left q10 q22 q24 q25 (Tropic.Op.divRow q10 q22 q23) q270 :);
                                                                       have q272 := (Tropic.Step.prod_right q10 (Slot.t s) q25 q26 rfl q271 :); (Tropic.Step.cmp_link _ q44 _ _ q245 q227 q272 :) :); have q274 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q10 q41 4 q22 41 rfl rfl) _ _ (Tropic.spot_intro q10 q41 10 q27 41 rfl rfl) (Classical.byContradiction q269) q273 (Tropic.Mag.twoMark q10 q43) :);
                                                                       have q275 := (Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q251 _ q274) :); have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q41 q43 _
                                                                       (Tropic.Mag.times _ _ _ _ q86 3) _ (@Tropic.Mag.plus q10 q41 q43 _ (@Tropic.Mag.weak q10 q41 q43 q44 _ _ q55 q30 _ (Tropic.spot_intro q10 q41 11 q30 41 rfl rfl)
                                                                       (Classical.byContradiction q226) q63 (Tropic.Mag.twoMark q10 q43)) _ q105)) _ q275 :); have q277 := (Tropic.Mag.plus _ _ _ _
                                                                       (Tropic.Mag.plus _ _ _ _ q46 _ q250) _ q276 :); have q279 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q41 0 q13 41 rfl rfl) _ _
                                                                       (Tropic.spot_intro q10 q41 1 q7 41 rfl rfl) q1 q16 _ q277 q278 :); have q280 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q279 q140) q146 :);
                                                                       have q281 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q280 q149) q154 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q281 q161) :)
                                                                     exact Classical.byContradiction q283)), add_comm,← a.rent_add] at h
  exact le_of_add_le_add_right h

set_option maxHeartbeats 4000000 in
theorem vol_canon :
    (a.deck .canon).vol =ₐ[z.r.v] a.rent + x*s.nu - z.fare z.q i * s.nu := by
  have e := a.shift z.worn_canon (z.worn_canon.untwist a.seat)
  rw [index_untwist a.live a.seat z.worn_canon,z.index_canon a.live,
    zero_add,← base,← a.rent_add] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.r
   let q5 := q3.G
   let q6 := Scale.R.val (vol (deck a Swatch.canon))
   let q7 := x * Slot.nu s
   let q8 := q3.q
   let q9 := Params.fare q2 q8 (hnatCast i) * Slot.nu s
   let q10 := Scale.R.val (rent a) + q7 - q9
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Scale.v q5
   let q15 := Tropic.Step.one q13
   let q17 := Scale.R.val (Scale.res q5 q9)
   let q18 := q9 - q17
   let q20 := Tropic.Step.two q13
   let q21 := q6 - q10
   let q22 := Params.floorWide q2
   let q23 := HB.ell (Slot.I s)
   let q24 := Tropic.Op.sub q13 q15 q23
   let q25 := Tropic.Op.sub q13 q22 q15
   let q26 := Scale.res q5 q7
   let q27 := Scale.R.val q26
   let q28 := q7 - q27
   let q29 := Scale.v q3.h
   let q30 := Tropic.Step.zero q13
   let q31 : (Hy ℝ) := hintCast (hnatCast i)
   let q32 := HPrime.log q8
   let q33 := q31 * q32
   let q34 : (Hy ℝ) := hnatCast q3.n
   let q35 := q33 / q34
   let q36 := q31 / q34
   have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q38 := Params.slotCap q2
   let q39 := Slot.t s * Slot.ell s
   let q40 := HB.a (Slot.I s)
   let q41 := Tropic.Op.inv q13 q40
   let q42 := Slot.mu s / Slot.a s
   let q43 := Tropic.Op.sub q13 (Slot.nu s) q42
   let q44 := HB.b (Slot.I s)
   let q45 := @Tropic.Basis.mk q13 33 (@Tropic.fork q13 28 (@Tropic.fork q13 13 (Tropic.fork q13 6 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => Tropic.Op.sub q13 q22 x) (Tropic.fork q13 1 (fun h => x) fun h => q22)) (Tropic.fork q13 4
     (Tropic.fork q13 3 (fun h => q24) fun h => q23) (Tropic.fork q13 5 (fun h => q15) fun h => q25))) (Tropic.fork q13 9 (Tropic.fork q13 7 (fun h => q7) (Tropic.fork q13 8 (fun h => q27) fun h => q28)) (Tropic.fork q13 11
     (Tropic.fork q13 10 (fun h => q21) fun h => q29) (Tropic.fork q13 12 (fun h => Tropic.Step.cost q13 q29) fun h => q14)))) (@Tropic.fork q13 20 (@Tropic.fork q13 16 (Tropic.fork q13 14 (fun h => Tropic.Step.cost q13 q14)
     (Tropic.fork q13 15 (fun h => Scale.R.val (rent a)) fun h => Scale.R.val (rent a) + q7)) (@Tropic.fork q13 18 (Tropic.fork q13 17 (fun h => q10) fun h => q9) (@Tropic.fork q13 19 (fun h => q6) (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val q5 0))))) (@Tropic.fork q13 24 (Tropic.fork q13 22 (Tropic.fork q13 21 (fun h => q30) fun h => Scale.R.val (rent a) + q27) (Tropic.fork q13 23 (fun h =>
     Scale.R.val (rent a + q26) - q17) fun h => q17)) (@Tropic.fork q13 26 (@Tropic.fork q13 25 (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
     (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val q5 0)) (Scale.R.val (rent a + q26) - q17)) (fun h => q18)) (Tropic.fork q13 27 (fun h => q3.bar) fun h => Slot.nu s))))) (Tropic.fork q13 43 (Tropic.fork q13 35 (Tropic.fork q13 31
     (Tropic.fork q13 29 (fun h => q31) (Tropic.fork q13 30 (fun h => q32) fun h => q33)) (Tropic.fork q13 33 (Tropic.fork q13 32 (fun h => Tropic.Op.inv q13 q34) fun h => q35) (Tropic.fork q13 34 (fun h => q36) fun h =>
     Tropic.Op.inv q13 2))) (Tropic.fork q13 39 (Tropic.fork q13 37 (Tropic.fork q13 36 (fun h => 1 / 2) fun h => Tropic.Op.sub q13 (1 / 2) q32) (Tropic.fork q13 38 (fun h => q38) fun h => Tropic.Step.cost q13 q38)) (Tropic.fork q13 41
     (Tropic.fork q13 40 (fun h => Slot.t s) fun h => q39) (Tropic.fork q13 42 (fun h => q41) fun h => q42)))) (Tropic.fork q13 50 (Tropic.fork q13 46 (Tropic.fork q13 44 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1))
     (Tropic.fork q13 45 (fun h => 2) fun h => Tropic.Op.sub q13 (Scale.v ⊥) 2)) (Tropic.fork q13 48 (Tropic.fork q13 47 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))
     (Tropic.fork q13 49 (fun h => Tropic.Op.sub q13 (Slot.t s) q38) fun h => Tropic.Op.sub q13 q41 q38))) (Tropic.fork q13 54 (Tropic.fork q13 52 (Tropic.fork q13 51 (fun h => q43) fun h => Tropic.Op.sub q13 (Slot.mu s / Slot.b s)
     (Slot.nu s)) (Tropic.fork q13 53 (fun h => Slot.mu s / Slot.b s) fun h => Tropic.Op.sub q13 q44 q40)) (Tropic.fork q13 56 (Tropic.fork q13 55 (fun h => q40) fun h => q44) (Tropic.fork q13 57 (fun h => 2 * Slot.a s) fun h =>
     Tropic.Op.sub q13 q44 (2 * Slot.a s)))))))
   have q46 := Tropic.spot_intro q13 q45 15 (Scale.R.val (rent a)) 33 rfl rfl
   have q47 := Tropic.spot_intro q13 q45 16 (Scale.R.val (rent a) + q7) 33 rfl rfl
   have q48 := Tropic.Lin.radd _ _ _ _ q46 _ _ (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) _ _ q47 (@Eq.refl (Hy ℝ) (Scale.R.val (rent a) + q7))
   have q49 := Tropic.Op.subRow q13 (Scale.R.val (rent a) + q7) q9
   have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q45 17 q10 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 18 q9 33 rfl rfl) _ _ q47 q49
   have q51 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.rzNeg _ _ _ q50)
   have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 17 q10 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 19 q6 33 rfl rfl) (Tropic.Op.subRow q13 q6 q10)
   have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 20 _ 33 rfl rfl) q30 _ (@Tropic.spot_intro q13 q45 21 q30 33 rfl rfl) q6 _
     (Tropic.spot_intro q13 q45 19 q6 33 rfl rfl) (@Tropic.Op.subRow q13 q6 q30)))
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 _ _ q46 q27 _ (@Tropic.spot_intro q13 q45 8 q27 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 22 _ 33 rfl rfl) rfl)) _ (@Tropic.Lin.radd q13 q45 _ _
     (@Tropic.spot_intro q13 q45 23 _ 33 rfl rfl) q17 _ (@Tropic.spot_intro q13 q45 24 q17 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 22 _ 33 rfl rfl) (@Tropic.Op.subRow q13 _ q17))
   have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 8 q27 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) (Tropic.Op.subRow q13 q7 q27)
   have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 q18 _ (@Tropic.spot_intro q13 q45 26 q18 33 rfl rfl) q17 _ (@Tropic.spot_intro q13 q45 24 q17 33 rfl rfl) q9 _
     (Tropic.spot_intro q13 q45 18 q9 33 rfl rfl) (@Tropic.Op.subRow q13 q9 q17)))
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 25 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 23 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 20 _ 33 rfl rfl)
     (@Tropic.Op.subRow q13 _ _))) _ q56
   have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q51 _ q53) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q57)
   have q59 := Tropic.Lin.ofGood _ _ false q21 false _ _ (Tropic.spot_intro q13 q45 21 q30 33 rfl rfl) rfl
   have q60 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q58) (Tropic.Pack.spot (Nat.pow 33 21)) q59
   have q64 := @Iff.mp _ (¬Tropic.Cmp q13 q20 q14 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
   have q65 := Tropic.Step.cmp_link q13 (Scale.v q3.sharp) q14 q15 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q64)
   have q80 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q81 := Scale.v (Params.d q2)
   have q82 := @Iff.mp _ (¬Tropic.Cmp q13 q81 q3.bar q15) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
   let q83 := Scale.v q3.u
   let q84 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q81 q4) q29) q14) q83
   have q85 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q84)
   have q86 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q85)
   have q87 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 q45 27 _ 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (And.left q80) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.rightMark _ _ _ _ q86)
   have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 27 _ 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q65 _ q87
     (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q89 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl)
   have q90 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q45 12 _ 33 rfl rfl) (@Tropic.Mag.rightMark q13 q84 _ q29 (Tropic.Mag.leftMark _ _ _ _ q85))
   have q91 := @Iff.mp _ (¬Tropic.Cmp q13 q4 q29 q15) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
   have q92 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q45 11 q29 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 12 _ 33 rfl rfl) (Tropic.Step.cost_lb q13 q29) (Tropic.Step.cmp_z _ _ _ _ q91) (Tropic.Mag.twoMark q13 q84)
   have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q84 _ q89) _ (Tropic.Mag.plus _ _ _ _ q90 _ q92)
   have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 11 q29 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q65 _ q93
     (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q95 := @Iff.mp _ (¬Tropic.Cmp q13 q29 q14 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q3)))
   have q96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q84 _ q89) _ (@Tropic.Mag.plus q13 q45 q84 _ (@Tropic.Mag.marked q13 q45 q84 q14 _ (@Tropic.spot_intro q13 q45 14 _ 33 rfl rfl) (@Tropic.Mag.rightMark q13 q84 _ q14 q85)) _
     (@Tropic.Mag.weak q13 q45 q84 q20 q14 _ (Tropic.spot_intro q13 q45 13 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 14 _ 33 rfl rfl) (@Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q13 q84)))
   have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 13 q14 33 rfl rfl) q95 q65 _ q96 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q98 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q88 q94) q97
   have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 q24 _ (@Tropic.spot_intro q13 q45 3 q24 33 rfl rfl) q23 _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) q15 _
     (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@Tropic.Op.subRow q13 q15 q23))) _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 q25 _ (@Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) q15 _
     (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q22 _ (@Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) (@Tropic.Op.subRow q13 q22 q15)))
   have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 0 _ 33 rfl rfl) x _ (@Tropic.spot_intro q13 q45 1 x 33 rfl rfl) q22 _ (@Tropic.spot_intro q13 q45 2 q22 33 rfl rfl)
     (@Tropic.Op.subRow q13 q22 x)) _ q105
   have q109 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q22 x)) (Tropic.Op.leSub q13 q22 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
   have q110 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q13 q45 0 _ 33 rfl rfl) q109
   have q113 := fun (q111 : ¬Tropic.Good q13 true false q24) => @Iff.mp (q23 < 1) _ (Tropic.Op.ltNot q13 q23 q15) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q15 q23) (@Tropic.Step.sign_cover q13 q24 q111))
   have q114 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q13 q45 3 q24 33 rfl rfl) (Classical.byContradiction q113)
   have q117 := fun (q115 : ¬Tropic.Good q13 true false q25) => @Iff.mp (1 < q22) _ (Tropic.Op.ltNot q13 q15 q22) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q22 q15)
     (@Tropic.Step.sign_cover q13 q25 q115))
   have q118 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) (Classical.byContradiction q117)
   have q119 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q114 (Tropic.Pack.spot (Nat.pow 33 6)) q118
   have q120 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q110 _ q119
   have q122 := fun (q104 : ¬Tropic.Cmp q13 q20 q23 x) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl) q104 :); have q108 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q23 _ q106) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) q107 :);
     (Tropic.Lin.finish q13 q45 true q23 true (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
        (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 33 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
        (Nat.pow 33 6))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q120) 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q13 q30 q23) (@HB.ell_pos _)) :)
   have q125 := fun (q123 : Tropic.Good q13 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q13 true true q23) (Tropic.Op.ltNot q13 q30 q23) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q13 q23 true q123)
   have q126 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q122) q125
   have q137 := Tropic.spot_intro q13 q45 12 (Tropic.Step.cost q13 q29) 33 rfl rfl
   have q138 := Tropic.Mag.rootMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q14 q4) q29)
   have q139 := Tropic.Mag.marked _ _ _ _ _ q137 (Tropic.Mag.rightMark _ _ _ _ q138)
   have q140 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q14 q4) q29)
   have q141 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q45 11 q29 33 rfl rfl) _ _ q137 (Tropic.Step.cost_lb q13 q29) (Tropic.Step.cmp_z _ _ _ _ q91) q140
   have q142 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q45 _ _ q89) _ (Tropic.Mag.plus _ _ _ _ q139 _ q141)
   have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 11 q29 33 rfl rfl) q91 q65 _ q142 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q45 _ q14 _ (@Tropic.spot_intro q13 q45 14 _ 33 rfl rfl) (@Tropic.Mag.leftMark q13 _ q14 q4 (@Tropic.Mag.leftMark q13 _ _ q29 q138))) _ (@Tropic.Mag.weak q13 q45 _ q20 q14 _
     (Tropic.spot_intro q13 q45 13 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 14 _ 33 rfl rfl) (@Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q64) q140)
   have q145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q45 _ _ q89) _ q144
   have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 13 q14 33 rfl rfl) q95 q65 _ q145 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q161 := Tropic.Mag.ofUnit _ _ q84 _ (Tropic.Mag.negUnit _ _ _ q89)
   have q173 := Tropic.spot_intro q13 q45 35 (Tropic.Op.inv q13 2) 33 rfl rfl
   have q174 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 2)
   have q175 := Tropic.Lin.rscale _ _ _ _ q173 _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ q174
   have q176 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q13 q15 2) (Tropic.Op.oneRow q13)
   have q177 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q45 36 (1 / 2) 33 rfl rfl) _ _ q173 _ _ q176
   have q178 := Tropic.Lin.rzPlus _ _ _ q175 _ (Tropic.Lin.rzTimes _ _ _ q177 2)
   have q179 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q13 q45 _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 37 _ 33 rfl rfl) q32 _ (Tropic.spot_intro q13 q45 30 q32 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 36
     (1 / 2) 33 rfl rfl) (@Tropic.Op.subRow q13 _ q32)) 2) _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 q24 _ (Tropic.spot_intro q13 q45 3 q24 33 rfl rfl) q23 _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) q15 _
     (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@Tropic.Op.subRow q13 q15 q23)))
   have q180 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q178 _ q179)
   have q183 := Tropic.spot_intro q13 q45 37 (Tropic.Op.sub q13 (1 / 2) q32) 33 rfl rfl
   have q184 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (1 / 2) q32)) (Tropic.Op.leSub q13 (1 / 2) q32) (@And.left _ _ (@HPrime.log_bounds q8))
   have q185 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q183 q184) 2
   have q186 := Tropic.Lin.plus _ _ _ _ _ q185 (Tropic.Pack.spot (Nat.pow 33 3)) q114
   have q189 := fun (q172 : ¬Tropic.Promo q13 true q23 q32) => have q181 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q45 30 q32 33 rfl rfl) q172 :); have q182 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 30))) q181 2 :); have q187 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q180 _ q182) _ q186 :);
     (Tropic.Lin.finish q13 q45 true q23 true (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 33 35)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 36)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 35)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 37)) (Tropic.Pack.spot (Nat.pow 33 30))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 36)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))))
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37))) 2) (Tropic.Pack.spot (Nat.pow 33 3)))) q187 0
        (@Tropic.checked q13 q45 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q30 q23) (HB.ell_pos (Slot.I s))) :)
   have q190 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q189)
   have q191 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 30 q32 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (Settings.q_log q3) (Tropic.Step.cmp_link _ q20 _ _ q190 q125) (@Tropic.Mag.rightMark q13 q84 _ q83
     (Tropic.Mag.rootMark q13 q84))
   have q199 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v q3.sharp) q34 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
   have q201 := fun (q198 : Tropic.Good q13 false false (Tropic.Op.inv q13 q34)) => have q200 := (Iff.mp (@Tropic.Step.inv_good q13 q34 _ rfl _ _) q198 :); (Tropic.Step.cmp_z _ _ _ _ q199 q200 :)
   have q208 := @Iff.mp _ (¬Tropic.Cmp q13 q38 q22 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q209 := Tropic.Mag.strong _ _ q84 _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) q208 q65
   have q213 := @Iff.mp _ (¬Tropic.Cmp q13 q83 q22 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
   have q214 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 q38 q83)
   have q219 := @Iff.mp _ (¬Tropic.Cmp q13 q83 q38 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
   have q220 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q45 _ q38 _ (@Tropic.spot_intro q13 q45 39 _ 33 rfl rfl) (@Tropic.Mag.leftMark q13 _ q38 q83 (@Tropic.Mag.rootMark q13 _))) _ (@Tropic.Mag.weak q13 q45 _ q20 q38 _
     (Tropic.spot_intro q13 q45 38 q38 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 39 _ 33 rfl rfl) (@Tropic.Step.cost_lb q13 q38) (@Tropic.Step.cmp_z q13 q83 q38 q15 q219) q214)
   have q221 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q45 _ _ q89) _ q220
   have q222 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 38 q38 33 rfl rfl) q219 q65 _ q221 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q224 := fun (q212 : Tropic.Cmp q13 q20 q22 q23) => have q215 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) q212
     (Tropic.Step.cmp_z _ _ _ _ q213) q214 :); have q216 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 q45 _ q20 q23 _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) q32 _ (Tropic.spot_intro q13 q45 30 q32 33 rfl rfl) q190 q125
     (@Tropic.Mag.twoMark q13 _)) _ q215 :); have q217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 q45 _ q83 q32 _ (Tropic.spot_intro q13 q45 30 q32 33 rfl rfl) q15 _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (Settings.q_log q3)
     (Tropic.Step.cmp_link _ q20 _ _ q190 q125) (@Tropic.Mag.rightMark q13 _ q38 q83 (@Tropic.Mag.rootMark q13 _))) _ q216 :); have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) q208 q65 _ q217 (@Tropic.checked q13 q45 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q218 q222) :)
   have q225 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) q224
   have q226 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q45 _ q22 _ q105) (Tropic.Pack.spot (Nat.pow 33 4)) q225
   have q229 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 q24 _ (Tropic.spot_intro q13 q45 3 q24 33 rfl rfl) q23 _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) q15 _
     (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@Tropic.Op.subRow q13 q15 q23)))
   have q233 := fun (q231 : ¬Tropic.Good q13 true false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q13 true true q23) (Tropic.Op.ltNot q13 q30 q23) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q231)
   have q234 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) (Classical.byContradiction q233)
   have q238 := fun (q236 : Tropic.Good q13 true true q24) => @Iff.mp (q23 < 1) _ (Tropic.Op.ltNot q13 q23 q15) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q15 q23) q236)
   have q240 := fun (q228 : ¬Tropic.Cmp q13 q20 q24 q15) => have q230 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q228 :); have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 5))) q230 (Tropic.Pack.spot (Nat.pow 33 4)) q234 :); (Tropic.Lin.finish q13 q45 true q24 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q13 q45 3 q24 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Lin.plus _ _ _ _ _ q229 _ q235) 0
                                                                         (@Tropic.checked q13 q45 _ 33 rfl rfl) q238 :)
   have q244 := fun (q241 : Tropic.Good q13 false false q24) => have q242 := (@Iff.mpr _ (Tropic.Good q13 true true q24) (Tropic.Op.leSub q13 q15 q23) (Tropic.Step.of_zero _ _ true q241) :);
     (@Iff.mp (q23 < 1) _ (Tropic.Op.ltNot q13 q23 q15) (Slot.ell_lt s) q242 :)
   have q245 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 3 q24 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (Classical.byContradiction q240) q244 (Tropic.Mag.twoMark q13 q38)
   have q248 := fun (q227 : Tropic.Cmp q13 q20 q22 q24) => have q246 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 3 q24 33 rfl rfl) q227 (Tropic.Step.cmp_z _ _ _ _ q213)
     (Tropic.Mag.twoMark q13 q38) :); have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) q208 q65 _ (Tropic.Mag.plus _ _ _ _ q245 _ q246)
     (@Tropic.checked q13 q45 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q247 :)
   have q249 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q45 3 q24 33 rfl rfl) q248
   have q253 := fun (q211 : ¬Tropic.Cmp q13 q20 q22 q25) => have q250 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) q211 :); have q251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 33 3)) q249 (Tropic.Pack.spot (Nat.pow 33 6)) q250 :); (Tropic.Lin.finish q13 q45 false q22 false (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 5)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                                        (Nat.pow 33 6)))) (Tropic.Lin.plus _ _ _ _ _ q226 _ q251) 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q213) :)
   have q254 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) (Classical.byContradiction q253) (Tropic.Step.cmp_z _ _ _ _ q213) (Tropic.Mag.twoMark q13 q84)
   have q256 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 0 _ 33 rfl rfl) x _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl) q22 _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl)
     (@Tropic.Op.subRow q13 q22 x)) _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 q25 _ (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) q15 _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q22 _
     (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) (@Tropic.Op.subRow q13 q22 q15)))
   have q259 := fun (q257 : ¬Tropic.Good q13 true false q15) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q257)
   have q260 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (Classical.byContradiction q259)
   have q261 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q256) (Tropic.Pack.spot (Nat.pow 33 5)) q260
   have q266 := fun (q264 : Tropic.Good q13 true true q25) => @Iff.mp (1 < q22) _ (Tropic.Op.ltNot q13 q15 q22) (@And.left _ _ (@Params.gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q22 q15) q264)
   have q268 := fun (q255 : ¬Tropic.Cmp q13 q20 q25 x) => have q262 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl) q255 :); have q263 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 1))) q262 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (@Tropic.Lin.ofGood q13 q45 _ q25 _ _ _ (@Tropic.spot_intro q13 q45 0 _ 33 rfl rfl) q109) :);
     (Tropic.Lin.finish q13 q45 true q25 true (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))))
        (Tropic.Lin.plus _ _ _ _ _ q261 _ q263) 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) q266 :)
   have q272 := fun (q269 : Tropic.Good q13 false false q25) => have q270 := (@Iff.mpr _ (Tropic.Good q13 true true q25) (Tropic.Op.leSub q13 q22 q15) (Tropic.Step.of_zero _ _ true q269) :);
     (@Iff.mp (1 < q22) _ (Tropic.Op.ltNot q13 q15 q22) (And.left (Params.gaps_floorWide q2)) q270 :)
   have q273 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl) (Classical.byContradiction q268) q272 (Tropic.Mag.twoMark q13 q84)
   have q277 := @Iff.mp _ (¬Tropic.Cmp q13 q83 q3.bar q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q278 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 27 _ 33 rfl rfl) q277 q65 _ q87 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   let q303 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q14 q83) q4) q29) q81
   have q315 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q303 _ q29 (@Tropic.Mag.leftMark q13 q303 _ q81 (@Tropic.Mag.rootMark q13 q303)))
   have q316 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 30 q32 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (Settings.q_log q3) (Tropic.Step.cmp_link _ q20 _ _ q190 q125) (Tropic.Mag.rightMark _ _ _ _ q315)
   have q328 := Tropic.Mag.strong _ _ q303 _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) q208 q65
   have q329 := Tropic.Mag.plus _ _ _ _ q328 _ (@Tropic.Mag.plus q13 q45 q303 _ (@Tropic.Mag.weak q13 q45 q303 q20 q22 _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) q25 _ (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl)
     (Classical.byContradiction q253) (Tropic.Step.cmp_z _ _ _ _ q213) (@Tropic.Mag.twoMark q13 q303)) _ (@Tropic.Mag.weak q13 q45 q303 q20 q25 _ (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) x _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl)
     (Classical.byContradiction q268) q272 (@Tropic.Mag.twoMark q13 q303)))
   have q332 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q303 _ q29 (@Tropic.Mag.leftMark q13 q303 _ q81 (@Tropic.Mag.rootMark q13 q303)))
   have q333 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 q45 27 _ 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (And.left q80) (Tropic.Step.cmp_z _ _ _ _ q82) q332
   have q334 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 27 _ 33 rfl rfl) q277 q65 _ q333 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q335 := Tropic.Mag.marked _ _ _ _ _ q137 (@Tropic.Mag.rightMark q13 q303 _ q29 (@Tropic.Mag.leftMark q13 q303 _ q81 (@Tropic.Mag.rootMark q13 q303)))
   have q336 := Tropic.Mag.plus _ _ _ _ q335 _ (@Tropic.Mag.weak q13 q45 q303 q20 q29 _ (Tropic.spot_intro q13 q45 11 q29 33 rfl rfl) _ _ q137 (Tropic.Step.cost_lb q13 q29) (Tropic.Step.cmp_z _ _ _ _ q91) (@Tropic.Mag.twoMark q13 q303))
   have q337 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q303 _ q89) _ q336
   have q338 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 11 q29 33 rfl rfl) q91 q65 _ q337 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q340 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q303 _ q89) _ (@Tropic.Mag.plus q13 q45 q303 _ (@Tropic.Mag.marked q13 q45 q303 q14 _ (@Tropic.spot_intro q13 q45 14 _ 33 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q315)) _
     (@Tropic.Mag.weak q13 q45 q303 q20 q14 _ (Tropic.spot_intro q13 q45 13 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 14 _ 33 rfl rfl) (@Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q64) (@Tropic.Mag.twoMark q13 q303)))
   have q341 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 13 q14 33 rfl rfl) q95 q65 _ q340 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q344 := Tropic.spot_intro q13 q45 40 (Slot.t s) 33 rfl rfl
   have q347 := fun (q345 : Tropic.Good q13 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q13 true true (Slot.t s)) (Tropic.Op.ltNot q13 q30 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q13 (Slot.t s) true q345)
   have q348 := Tropic.Step.prod_nz q13 (Slot.t s) q23 q39 rfl q347 q125
   have q349 := Tropic.Mag.ofMul _ _ _ _ q344 _ _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 41 q39 33 rfl rfl) rfl q348
   let q350 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q14 q81) q4) q29) q38
   have q355 := fun (q353 : Tropic.Good q13 false false q41) => @Iff.mp (0 < q40) (¬Tropic.Good q13 true true q40) (Tropic.Op.ltNot q13 q30 q40) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q40 q41 rfl _ _)
     (@Tropic.Step.of_zero q13 q41 _ q353))
   have q356 := Tropic.Step.prod_nz _ q39 _ q42 (Tropic.Op.divRow q13 q39 q40) q348 q355
   have q357 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q45 41 q39 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 42 q41 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 43 q42 33 rfl rfl) (Tropic.Op.divRow q13 q39 q40) q356
   have q358 := Tropic.spot_intro q13 q45 44 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 33 rfl rfl
   have q360 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q45 45 2 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.Op.castRow q13 2)
   have q361 := Tropic.Lin.rzPlus _ _ _ q360 _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 46 _ 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 45 2 33 rfl rfl) _ _
     (@Tropic.spot_intro q13 q45 47 _ 33 rfl rfl) (@Tropic.Op.subRow q13 _ _)))
   have q362 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 q24 _ (Tropic.spot_intro q13 q45 3 q24 33 rfl rfl) q23 _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) q15 _
     (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@Tropic.Op.subRow q13 q15 q23))) 2
   have q363 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 48 _ 33 rfl rfl) _ _ q358 _ _ (@Tropic.spot_intro q13 q45 47 _ 33 rfl rfl) (@Tropic.Op.subRow q13 _ _)) _ q362
   have q364 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q361 _ q363)
   have q365 := Tropic.spot_intro q13 q45 46 (Tropic.Op.sub q13 (Scale.v ⊥) 2) 33 rfl rfl
   have q366 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 _ _) Scale.v_bot)
   have q367 := Tropic.Lin.plus _ _ _ _ _ q364 (Tropic.Pack.spot (Nat.pow 33 46)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q365 q366)
   have q368 := Tropic.spot_intro q13 q45 48 (Tropic.Op.sub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 33 rfl rfl
   have q369 := Tropic.Op.eqSub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
   have q370 := @Iff.mp _ (Tropic.Good q13 false false (Tropic.Op.sub q13 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q369 rfl
   have q371 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ q368 (Tropic.Step.of_zero _ _ true q370)
   have q372 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q114 2
   have q373 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 48))) q371 _ q372
   have q376 := fun (q359 : ¬Tropic.Promo q13 true q23 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q374 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 44)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q358 q359) _ q373 :); (Tropic.Lin.finish q13 q45 true q23 true (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 2)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 46)) (Tropic.Pack.spot (Nat.pow 33 45))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 33 47)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 48)) (Tropic.Pack.spot (Nat.pow 33 44))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 33 47)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot
                                                                 (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) 2))) (Tropic.Pack.spot (Nat.pow 33 46))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 33 44))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 48))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 2))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q367 _ q374) 1 (@Tropic.checked q13 q45 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q30 q23) (HB.ell_pos (Slot.I s))) :)
   have q377 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q376)
   have q378 := Tropic.Mag.weak _ _ _ q20 _ _ q358 _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q20 _ _ q377 q125) (Tropic.Mag.twoMark q13 q350)
   have q379 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
   have q380 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q350 _ q29 (@Tropic.Mag.leftMark q13 q350 _ q38 (@Tropic.Mag.rootMark q13 q350)))
   have q381 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q379 q126 (Tropic.Mag.rightMark _ _ _ _ q380)
   have q382 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q350 _ q357) _ (Tropic.Mag.plus _ _ _ _ q378 _ q381)
   have q383 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q45 39 _ 33 rfl rfl) (@Tropic.Mag.rightMark q13 q350 _ q38 (@Tropic.Mag.rootMark q13 q350))
   have q384 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q13 q45 4 q23 33 rfl rfl) _ _ q358 q377 q125 (Tropic.Mag.twoMark q13 q350)
   have q385 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q45 q350 _ (@Tropic.Mag.weak q13 q45 q350 q20 q38 _ (Tropic.spot_intro q13 q45 38 q38 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 39 _ 33 rfl rfl) (@Tropic.Step.cost_lb q13 q38)
     (@Tropic.Step.cmp_z q13 q83 q38 q15 q219) (Tropic.Mag.twoMark q13 q350)) 2) _ q384
   have q386 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q383 2) _ q385
   have q389 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
   have q390 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.t s) q38)) (Tropic.Op.leSub q13 (Slot.t s) q38) q389
   have q391 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q13 q45 49 _ 33 rfl rfl) q390
   have q395 := fun (q387 : ¬Tropic.Promo q13 true (Slot.t s) q38) => have q388 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q45 38 q38 33 rfl rfl) q387 :); have q392 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 38))) q388 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 49))) q391 :); have q393 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q45 _ _ _ (@Tropic.Lin.radd q13 q45 _ _
     (@Tropic.spot_intro q13 q45 49 _ 33 rfl rfl) q38 _ (Tropic.spot_intro q13 q45 38 q38 33 rfl rfl) _ _ q344 (@Tropic.Op.subRow q13 _ q38))) _ q392 :);
     (Tropic.Lin.finish q13 q45 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 40)) q344 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 49)) (Tropic.Pack.spot (Nat.pow 33 38))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 40)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 49))))) q393 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q13 q30 (Slot.t s)) (Slot.t_pos s)) :)
   have q396 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q395)
   have q397 := Tropic.Mag.weak _ _ _ q20 _ _ q344 _ _ (Tropic.spot_intro q13 q45 38 q38 33 rfl rfl) q396 q347 (Tropic.Mag.twoMark q13 q350)
   have q400 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
   have q401 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q41 q38)) (Tropic.Op.leSub q13 q41 q38) q400
   have q402 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (@Tropic.spot_intro q13 q45 50 _ 33 rfl rfl) q401
   have q407 := fun (q405 : Tropic.Good q13 true true q41) => @Iff.mp (0 < q40) (¬Tropic.Good q13 true true q40) (Tropic.Op.ltNot q13 q30 q40) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q40 q41 rfl _ _) q405)
   have q409 := fun (q398 : ¬Tropic.Cmp q13 q20 q41 q38) => have q399 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q45 38 q38 33 rfl rfl) q398 :); have q403 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 38))) q399 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 50))) q402 :); have q404 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q45 _ q41 _ (@Tropic.Lin.radd q13 q45 _ _
     (@Tropic.spot_intro q13 q45 50 _ 33 rfl rfl) q38 _ (Tropic.spot_intro q13 q45 38 q38 33 rfl rfl) q41 _ (Tropic.spot_intro q13 q45 42 q41 33 rfl rfl) (@Tropic.Op.subRow q13 q41 q38))) _ q403 :);
     (Tropic.Lin.finish q13 q45 true q41 true (Tropic.Pack.spot (Nat.pow 33 42)) (Tropic.spot_intro q13 q45 42 q41 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 50)) (Tropic.Pack.spot
        (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 50))))) q404 0
        (@Tropic.checked q13 q45 _ 33 rfl rfl) q407 :)
   have q410 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 42 q41 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 38 q38 33 rfl rfl) (Classical.byContradiction q409) q355 (Tropic.Mag.twoMark q13 q350)
   have q411 := Tropic.spot_intro q13 q45 28 (Slot.nu s) 33 rfl rfl
   have q413 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 q43 _ (Tropic.spot_intro q13 q45 51 q43 33 rfl rfl) q42 _ (Tropic.spot_intro q13 q45 43 q42 33 rfl rfl) _ _ q411
     (@Tropic.Op.subRow q13 _ q42)))
   have q418 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q350 _ q29 (@Tropic.Mag.leftMark q13 q350 _ q38 (@Tropic.Mag.rootMark q13 q350)))
   have q419 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 q45 27 _ 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (And.left q80) (Tropic.Step.cmp_z _ _ _ _ q82) q418
   have q420 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 27 _ 33 rfl rfl) q82 q65 _ q419 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q421 := Tropic.Mag.marked _ _ _ _ _ q137 (@Tropic.Mag.rightMark q13 q350 _ q29 (@Tropic.Mag.leftMark q13 q350 _ q38 (@Tropic.Mag.rootMark q13 q350)))
   have q422 := Tropic.Mag.plus _ _ _ _ q421 _ (@Tropic.Mag.weak q13 q45 q350 q20 q29 _ (Tropic.spot_intro q13 q45 11 q29 33 rfl rfl) _ _ q137 (Tropic.Step.cost_lb q13 q29) (Tropic.Step.cmp_z _ _ _ _ q91) (Tropic.Mag.twoMark q13 q350))
   have q423 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q350 _ q89) _ q422
   have q424 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 11 q29 33 rfl rfl) q91 q65 _ q423 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q426 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q350 _ q89) _ (@Tropic.Mag.plus q13 q45 q350 _ (@Tropic.Mag.marked q13 q45 q350 q14 _ (@Tropic.spot_intro q13 q45 14 _ 33 rfl rfl)
     (@Tropic.Mag.leftMark q13 q350 q14 q81 q380)) _ (@Tropic.Mag.weak q13 q45 q350 q20 q14 _ (Tropic.spot_intro q13 q45 13 q14 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 14 _ 33 rfl rfl) (@Tropic.Step.cost_lb q13 q14)
     (Tropic.Step.cmp_z _ _ _ _ q64) (Tropic.Mag.twoMark q13 q350)))
   have q427 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 13 q14 33 rfl rfl) q95 q65 _ q426 (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q428 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) q208 q65 _ (@Tropic.Mag.plus q13 q45 q350 _ q381 _ (@Tropic.Mag.plus q13 q45 q350 _
     (@Tropic.Mag.weak q13 q45 q350 q20 q22 _ (Tropic.spot_intro q13 q45 2 q22 33 rfl rfl) q25 _ (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) (Classical.byContradiction q253) (Tropic.Step.cmp_z _ _ _ _ q213) (Tropic.Mag.twoMark q13 q350)) _
     (@Tropic.Mag.weak q13 q45 q350 q20 q25 _ (Tropic.spot_intro q13 q45 6 q25 33 rfl rfl) x _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl) (Classical.byContradiction q268) q272 (Tropic.Mag.twoMark q13 q350))))
     (@Tropic.checked q13 q45 _ 33 rfl rfl)
   have q438 := Tropic.Lin.ofZero _ _ true q43 _ (@Tropic.Lin.rzPlus q13 q45 _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 52 _ 33 rfl rfl) _ _ q411 _ _ (@Tropic.spot_intro q13 q45 53 _ 33 rfl rfl)
     (@Tropic.Op.subRow q13 _ _)) _ (@Tropic.Lin.radd q13 q45 q43 _ (Tropic.spot_intro q13 q45 51 q43 33 rfl rfl) q42 _ (Tropic.spot_intro q13 q45 43 q42 33 rfl rfl) _ _ q411 (@Tropic.Op.subRow q13 _ q42)))
   have q439 := Tropic.spot_intro q13 q45 53 (Slot.mu s / Slot.b s) 33 rfl rfl
   have q442 := fun (q440 : ¬Tropic.Good q13 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q13 true true (Slot.t s)) (Tropic.Op.ltNot q13 q30 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q440)
   have q443 := Tropic.Step.prod_sign q13 (Slot.t s) q23 q39 rfl false false (Classical.byContradiction q442) (Classical.byContradiction q233)
   let q444 := Tropic.Op.inv q13 q44
   have q446 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 54 _ 33 rfl rfl) q40 _ (@Tropic.spot_intro q13 q45 55 q40 33 rfl rfl) q44 _
     (Tropic.spot_intro q13 q45 56 q44 33 rfl rfl) (@Tropic.Op.subRow q13 q44 q40))) 2
   have q447 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q45 _ (@Tropic.Lin.rscale q13 q45 _ _ (@Tropic.spot_intro q13 q45 57 _ 33 rfl rfl) q40 _ (@Tropic.spot_intro q13 q45 55 q40 33 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q13 _ q40 _ 1 2 rfl (Tropic.Op.castRow q13 2)))) _ (@Tropic.Lin.radd q13 q45 _ _ (@Tropic.spot_intro q13 q45 58 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 57 _ 33 rfl rfl) q44 _
     (Tropic.spot_intro q13 q45 56 q44 33 rfl rfl) (@Tropic.Op.subRow q13 q44 _))
   have q448 := Tropic.Lin.ofZero _ _ true q44 _ (Tropic.Lin.rzPlus _ _ _ q446 _ q447)
   have q449 := Tropic.spot_intro q13 q45 54 (Tropic.Op.sub q13 q44 q40) 33 rfl rfl
   have q452 := fun (q450 : ¬Tropic.Good q13 true false (Tropic.Op.sub q13 q44 q40)) => Iff.mp (Tropic.Op.ltNot q13 q40 q44) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q44 q40) (@Tropic.Step.sign_cover q13 _ q450))
   have q453 := Tropic.Lin.ofGood _ _ _ q44 _ _ _ q449 (Classical.byContradiction q452)
   have q454 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 54)) q453 2
   have q455 := Tropic.spot_intro q13 q45 58 (Tropic.Op.sub q13 q44 (2 * Slot.a s)) 33 rfl rfl
   have q456 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q44 (2 * Slot.a s))) (Tropic.Op.leSub q13 q44 (2 * Slot.a s)) (Params.b_le s)
   have q457 := Tropic.Lin.plus _ _ _ _ _ q454 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 58))) (Tropic.Lin.ofGood _ _ _ q44 _ _ _ q455 q456)
   have q459 := fun (q445 : ¬Tropic.Good q13 true false q44) => Tropic.Lin.finish q13 q45 true q44 false (Tropic.Pack.spot (Nat.pow 33 56)) (Tropic.spot_intro q13 q45 56 q44 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 54)) (Tropic.Pack.spot (Nat.pow 33 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 56))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 57)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 55)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 58))
     (Tropic.Pack.spot (Nat.pow 33 57))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 56)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 54)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 58)))))
     (Tropic.Lin.plus _ _ _ _ _ q448 _ q457) 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) q445
   have q460 := Iff.mpr (Tropic.Step.inv_good q13 q44 q444 rfl true false) (Classical.byContradiction q459)
   have q461 := Tropic.Step.prod_sign q13 q39 q444 (Slot.mu s / Slot.b s) (Tropic.Op.divRow q13 q39 q44) false false q443 q460
   have q462 := Tropic.Lin.plus _ _ _ _ _ q438 (Tropic.Pack.spot (Nat.pow 33 53)) (Tropic.Lin.ofGood _ _ _ q43 false _ _ q439 q461)
   have q463 := Tropic.spot_intro q13 q45 52 (Tropic.Op.sub q13 (Slot.mu s / Slot.b s) (Slot.nu s)) 33 rfl rfl
   have q464 := Tropic.Op.leSub q13 (Slot.mu s / Slot.b s) (Slot.nu s)
   have q465 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.mu s / Slot.b s) (Slot.nu s))) q464 (And.left (Slot.nu_bounds s))
   have q502 := fun (q1 : ¬AlmostEq q4 q6 q10) => have q63 := (fun (q62 : ¬Tropic.Cmp q13 q4 q15 q21) => q1 (@Iff.mpr _ _ (@Iff.refl _) q62) :); have q66 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q63) q65 :);
     have q68 := (fun (q61 : @Tropic.Cmp q13 q20 q21 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6
     (@Scale.R.val q5 0)) (Scale.R.val (rent a + q26) - q17))) => have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 q45 25 _ 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e)
     (Tropic.Step.cmp_link _ _ _ _ q61 q66) _ (@Tropic.Mag.plus q13 q45 q4 _ (@Tropic.Mag.weak q13 q45 q4 q4 q15 _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q21 _ (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl)
     (Classical.byContradiction q63) q65 (@Tropic.Mag.rootMark q13 q4)) _ (@Tropic.Mag.weak q13 q45 q4 q20 q21 _ (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 25 _ 33 rfl rfl) q61 q66
     (@Tropic.Mag.twoMark q13 q4))) (@Tropic.checked q13 q45 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q13 q45 25 _ 33 rfl rfl) q68 :);
     have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) (Classical.byContradiction q63) q65 (@Tropic.Mag.rightMark q13 _ q14 q4
     (@Tropic.Mag.leftMark q13 _ _ q29 (@Tropic.Mag.rootMark q13 _))) :); have q481 := (fun (q72 : ¬Tropic.Good q13 false false (Slot.nu s)) => have q127 := (Tropic.Step.prod_nz q13 x (Slot.nu s) q7 rfl q126 q72 :);
     have q162 := (Tropic.Mag.ofUnit _ _ q84 _ (@Tropic.Mag.negUnit q13 q45 _ (@Tropic.Mag.ofMul q13 q45 x _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 28 _ 33 rfl rfl) q7 _
     (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) rfl q127)) :); have q280 := (fun (q79 : Tropic.Cmp q13 q20 q7 q27) => have q128 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 8 q27 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@Scale.R.mod q5 q26) (Tropic.Step.cmp_link _ _ _ _ q79 q127) (Tropic.Mag.rootMark q13 q14) :); have q129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 8 q27 33 rfl rfl) q79 q127 (Tropic.Mag.twoMark q13 q14) :); have q131 := (fun (q103 : ¬Tropic.Cmp q13 q14 q7 q15) => have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) q103 q65 _ (Tropic.Mag.plus _ _ _ _ q128 _ q129) (@Tropic.checked q13 q45 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :) :);
     have q132 := (Tropic.Op.impApp _ _ (@Scale.res_approx q5 q7) (Classical.byContradiction q131) :); have q133 := (@Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q28) (@Iff.refl _) q132 :); have q148 := (fun (q102 : Tropic.Cmp q13 q20 q21 q28) =>
     have q135 := (Tropic.Mag.plus _ _ _ _ q134 _ (@Tropic.Mag.weak q13 q45 _ q20 q21 _ (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) q28 _ (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) q102 q66 (@Tropic.Mag.twoMark q13 _)) :);
     have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q133 (Tropic.Step.cmp_link _ _ _ _ q102 q66) _ q135 (@Tropic.checked q13 q45 _ 33 rfl rfl) :);
     have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q136 q143) q146 :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) q148 :);
     have q154 := (fun (q101 : ¬Tropic.Cmp q13 q20 q21 q18) => have q150 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q45 26 q18 33 rfl rfl) q101 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 9))) q149 (Tropic.Pack.spot (Nat.pow 33 26)) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 25)) q69 _ q151 :); (Tropic.Lin.finish q13 q45 false q21 false (Tropic.Pack.spot
     (Nat.pow 33 10)) (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
     (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot
     (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18))))))))) (Tropic.Pack.spot
     (Nat.pow 33 21))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.spot (Nat.pow 33 26))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q152) 0
     (@Tropic.checked q13 q45 _ 33 rfl rfl) q66 :) :); have q155 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q66 :); have q158 := (fun (q100 : ¬Tropic.Cmp q13 q14 q15 q18) =>
     have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 26 q18 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q100 q155 _ (@Tropic.Mag.plus q13 q45 _ _ q134 _ (@Tropic.Mag.weak q13 q45 _ q20 q21 _
     (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) q18 _ (Tropic.spot_intro q13 q45 26 q18 33 rfl rfl) (Classical.byContradiction q154) q66 q140)) (@Tropic.checked q13 q45 _ 33 rfl rfl) :); have q157 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q156 q143) q146 :); (Tropic.Mag.finish _ _ q157 :) :); have q160 := (fun (q99 : Tropic.Cmp q13 q14 q9 q15) => @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q18) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx q5 q9) q99) (Classical.byContradiction q158) :); have q165 := (fun (q163 : Tropic.Good q13 false false q33) => have q164 := (Tropic.Step.prod_left q13 q35 (Slot.nu s) q9 rfl (@Tropic.Step.prod_left q13 q33 _ q35
     (@Tropic.Op.divRow q13 q33 q34) q163) :); (Tropic.Step.cmp_z _ _ _ _ q160 q164 :) :); have q166 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q45 29 q31 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 30 q32 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 31 q33 33 rfl rfl) rfl q165 :); have q167 := (Tropic.Mag.plus _ _ _ _ q162 _ (Tropic.Mag.ofUnit _ _ q84 _ q166) :); have q170 := (fun (q168 : Tropic.Good q13 false false q35) =>
     have q169 := (Tropic.Step.prod_left q13 q35 (Slot.nu s) q9 rfl q168 :); (Tropic.Step.cmp_z _ _ _ _ q160 q169 :) :); have q171 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q45 31 q33 33 rfl rfl) _ _
     (@Tropic.spot_intro q13 q45 32 _ 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 33 q35 33 rfl rfl) (Tropic.Op.divRow q13 q33 q34) q170 :); have q192 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q45 q84 _
     (@Tropic.Mag.ofMul q13 q45 q35 _ (Tropic.spot_intro q13 q45 33 q35 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 28 _ 33 rfl rfl) q9 _ (Tropic.spot_intro q13 q45 18 q9 33 rfl rfl) rfl (@Tropic.Step.cmp_z q13 q14 q9 q15 q160))) _ q191 :);
     have q193 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q84 _ q171) _ q192 :); have q194 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q161 _ q167) _ q193 :); have q197 := (fun (q195 : Tropic.Good q13 false false q31) =>
     have q196 := (Tropic.Step.prod_left q13 q35 (Slot.nu s) q9 rfl (@Tropic.Step.prod_left q13 q33 _ q35 (Tropic.Op.divRow q13 q33 q34) (@Tropic.Step.prod_left q13 q31 q32 q33 rfl q195)) :); (Tropic.Step.cmp_z _ _ _ _ q160 q196 :) :);
     have q202 := (Tropic.Step.prod_nz q13 q31 (Tropic.Op.inv q13 q34) q36 (Tropic.Op.divRow q13 q31 q34) q197 q201 :); have q203 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q45 29 q31 33 rfl rfl) _ _
     (@Tropic.spot_intro q13 q45 32 _ 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 34 q36 33 rfl rfl) (Tropic.Op.divRow q13 q31 q34) q202 :); have q204 := (Tropic.Mag.ofUnit _ _ q84 _ (Tropic.Mag.negUnit _ _ _ q203) :);
     have q205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 34 q36 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@Tropic.Op.impApp _ _ (@seat z s x i) a) q202 (Tropic.Mag.leftMark _ _ _ _ q86) :);
     have q206 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 8 q27 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@Scale.R.mod q5 q26) (Tropic.Step.cmp_link _ _ _ _ q79 q127)
     (@Tropic.Mag.rightMark q13 q84 _ q14 q85) :); have q207 := (Tropic.Mag.plus _ _ _ _ q204 _ (Tropic.Mag.plus _ _ _ _ q205 _ q206) :); have q210 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 8 q27 33 rfl rfl) q79 q127 (Tropic.Mag.twoMark q13 q84) :); have q274 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q209 _ q210) _ (Tropic.Mag.plus _ _ _ _ q254 _ q273) :);
     have q275 := (Tropic.Mag.plus _ _ _ _ q194 _ (Tropic.Mag.plus _ _ _ _ q207 _ q274) :); have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 18 q9 33 rfl rfl) q160 q65 _ q275 (@Tropic.checked q13 q45 _ 33 rfl rfl) :); have q279 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q276) q278 :); (Tropic.Mag.finish _ _ q279 :) :);
     have q281 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q45 8 q27 33 rfl rfl) q280 :); have q286 := (fun (q78 : ¬Tropic.Cmp q13 q20 q7 q28) => have q282 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) q78 :); have q283 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 8)) q281 (Tropic.Pack.spot (Nat.pow 33 9)) q282 :); have q284 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q13 q45 _ q7 _ (@Tropic.Lin.rzNeg q13 q45 _ q55)) _ q283 :); (Tropic.Lin.finish q13 q45 false q7 false (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8))
     (Tropic.Pack.spot (Nat.pow 33 9)))) q284 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) q127 :) :); have q287 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q286) q127 :); have q304 := (Tropic.Mag.ofUnit _ _ q303 _
     (@Tropic.Mag.negUnit q13 q45 _ (@Tropic.Mag.ofMul q13 q45 x _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 28 _ 33 rfl rfl) q7 _ (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) rfl q127)) :); have q343 := (fun
     (q73 : Tropic.Cmp q13 q14 q7 q15) => have q290 := (fun (q77 : Tropic.Cmp q13 q20 q21 q28) => have q288 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q5 q7) q73)) q287 _ (@Tropic.Mag.plus q13 q45 _ _ q134 _ (@Tropic.Mag.weak q13 q45 _ q20 q21 _ (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) q28 _
     (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) q77 q66 q140)) (@Tropic.checked q13 q45 _ 33 rfl rfl) :); have q289 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q288 q143) q146 :); (Tropic.Mag.finish _ _ q289 :) :);
     have q291 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) q290 :); have q296 := (fun (q76 : ¬Tropic.Cmp q13 q20 q21 q18) => have q292 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q13 q45 26 q18 33 rfl rfl) q76 :); have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q291 (Tropic.Pack.spot (Nat.pow 33 26)) q292 :); have q294 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 33 25)) q69 _ q293 :); (Tropic.Lin.finish q13 q45 false q21 false (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10))
     (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 19))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 24)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18))))))))) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))
     (Tropic.Pack.spot (Nat.pow 33 26))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q294) 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) q66 :) :); have q297 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q296) q66 :); have q300 := (fun
     (q75 : ¬Tropic.Cmp q13 q14 q15 q18) => have q298 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 26 q18 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q75 q297 _ (@Tropic.Mag.plus q13 q45 _ _ q134 _
     (@Tropic.Mag.weak q13 q45 _ q20 q21 _ (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) q18 _ (Tropic.spot_intro q13 q45 26 q18 33 rfl rfl) (Classical.byContradiction q296) q66 q140)) (@Tropic.checked q13 q45 _ 33 rfl rfl) :);
     have q299 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q298 q143) q146 :); (Tropic.Mag.finish _ _ q299 :) :); have q302 := (fun (q74 : Tropic.Cmp q13 q14 q9 q15) => @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q18) (@Iff.refl _)
     (@Tropic.Op.impApp _ _ (@Scale.res_approx q5 q9) q74) (Classical.byContradiction q300) :); have q307 := (fun (q305 : Tropic.Good q13 false false q33) => have q306 := (Tropic.Step.prod_left q13 q35 (Slot.nu s) q9 rfl
     (@Tropic.Step.prod_left q13 q33 _ q35 (Tropic.Op.divRow q13 q33 q34) q305) :); (Tropic.Step.cmp_z _ _ _ _ q302 q306 :) :); have q308 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q45 29 q31 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 30 q32 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 31 q33 33 rfl rfl) rfl q307 :); have q309 := (Tropic.Mag.plus _ _ _ _ q304 _ (Tropic.Mag.ofUnit _ _ q303 _ q308) :); have q310 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q13 q45 _ _ (Tropic.Mag.negUnit _ _ _ q89)) _ q309 :); have q313 := (fun (q311 : Tropic.Good q13 false false q35) => have q312 := (Tropic.Step.prod_left q13 q35 (Slot.nu s) q9 rfl q311 :);
     (Tropic.Step.cmp_z _ _ _ _ q302 q312 :) :); have q314 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q45 31 q33 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 32 _ 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 33 q35 33 rfl rfl)
     (Tropic.Op.divRow q13 q33 q34) q313 :); have q317 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q45 q303 _ (@Tropic.Mag.ofMul q13 q45 q35 _ (Tropic.spot_intro q13 q45 33 q35 33 rfl rfl) _ _
     (@Tropic.spot_intro q13 q45 28 _ 33 rfl rfl) q9 _ (Tropic.spot_intro q13 q45 18 q9 33 rfl rfl) rfl (@Tropic.Step.cmp_z q13 q14 q9 q15 q302))) _ q316 :); have q318 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q303 _ q314) _ q317 :); have q321 := (fun (q319 : Tropic.Good q13 false false q31) => have q320 := (Tropic.Step.prod_left q13 q35 (Slot.nu s) q9 rfl (@Tropic.Step.prod_left q13 q33 _ q35
     (Tropic.Op.divRow q13 q33 q34) (@Tropic.Step.prod_left q13 q31 q32 q33 rfl q319)) :); (Tropic.Step.cmp_z _ _ _ _ q302 q320 :) :); have q322 := (Tropic.Step.prod_nz q13 q31 (Tropic.Op.inv q13 q34) q36
     (Tropic.Op.divRow q13 q31 q34) q321 q201 :); have q323 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q45 29 q31 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 32 _ 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 34 q36 33 rfl rfl)
     (Tropic.Op.divRow q13 q31 q34) q322 :); have q324 := (Tropic.Mag.ofUnit _ _ q303 _ (Tropic.Mag.negUnit _ _ _ q323) :); have q325 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 34 q36 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) (@Tropic.Op.impApp _ _ (@seat z s x i) a) q322 (@Tropic.Mag.rightMark q13 q303 _ q81 (@Tropic.Mag.rootMark q13 q303)) :); have q326 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q73 q127 (Tropic.Mag.leftMark _ _ _ _ q315) :); have q327 := (Tropic.Mag.plus _ _ _ _ q324 _ (Tropic.Mag.plus _ _ _ _ q325 _ q326) :);
     have q330 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q310 _ q318) _ (Tropic.Mag.plus _ _ _ _ q327 _ q329) :); have q331 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 18 q9 33 rfl rfl) q302 q65 _ q330 (@Tropic.checked q13 q45 _ 33 rfl rfl) :); have q339 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q331 q334) q338 :); have q342 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q339 q341) (@Tropic.Mag.forceOut q13 q45 q303 q81 q15 _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (@Tropic.spot_intro q13 q45 27 _ 33 rfl rfl) q82 q65 _ q333
     (@Tropic.checked q13 q45 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ q342 :) :); have q351 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q45 _ _ (@Tropic.Mag.ofMul q13 q45 x _ (Tropic.spot_intro q13 q45 1 x 33 rfl rfl) _ _
     (@Tropic.spot_intro q13 q45 28 _ 33 rfl rfl) q7 _ (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) rfl q127)) _ (Tropic.Mag.ofUnit _ _ q350 _ q349) :); have q352 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q45 _ _
     (Tropic.Mag.negUnit _ _ _ q89)) _ q351 :); have q430 := (fun (q414 : Tropic.Cmp q13 q20 (Slot.nu s) q42) => have q415 := (Tropic.Mag.plus _ _ _ _ q386 _ (@Tropic.Mag.plus q13 q45 q350 _ q397 _ (@Tropic.Mag.plus q13 q45 q350 _ q410 _
     (@Tropic.Mag.weak q13 q45 q350 q20 _ _ q411 q42 _ (Tropic.spot_intro q13 q45 43 q42 33 rfl rfl) q414 q72 (Tropic.Mag.twoMark q13 q350)))) :); have q416 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q352 _ q382) _ q415 :);
     have q417 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) q343 q65 _ q416 (@Tropic.checked q13 q45 _ 33 rfl rfl) :);
     have q425 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q417 q420) q424 :); have q429 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q425 q427) q428 :); (Tropic.Mag.finish _ _ q429 :) :);
     have q431 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q45 43 q42 33 rfl rfl) q430 :); have q435 := (fun (q412 : ¬Tropic.Cmp q13 q20 (Slot.nu s) q43) => have q432 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q13 q45 51 q43 33 rfl rfl) q412 :); have q433 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 43)) q431 (Tropic.Pack.spot (Nat.pow 33 51)) q432 :); (Tropic.Lin.finish q13 q45 false (Slot.nu s) false
     (Tropic.Pack.spot (Nat.pow 33 28)) q411 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 51)) (Tropic.Pack.spot (Nat.pow 33 43))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 28))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 43)) (Tropic.Pack.spot (Nat.pow 33 51)))) (Tropic.Lin.plus _ _ _ _ _ q413 _ q433) 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) q72 :) :);
     have q436 := (Tropic.Mag.weak _ _ _ _ _ _ q411 _ _ (Tropic.spot_intro q13 q45 51 q43 33 rfl rfl) (Classical.byContradiction q435) q72 (Tropic.Mag.twoMark q13 q350) :); have q471 := (fun (q468 : Tropic.Good q13 true false q43) =>
     have q469 := (Tropic.Step.sign_zero _ _ q468 (@Iff.mp _ _ (@Tropic.Op.leSub q13 _ q42) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q435) q72 q469 :) :); have q473 := (fun
     (q437 : ¬Tropic.Cmp q13 q20 q43 q42) => have q466 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q45 43 q42 33 rfl rfl) q437 :); have q467 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 52))) (Tropic.Lin.ofGood _ _ _ q43 _ _ _ q463 q465) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 43))) q466 :); (Tropic.Lin.finish q13 q45 true q43 false (Tropic.Pack.spot (Nat.pow 33 51))
     (Tropic.spot_intro q13 q45 51 q43 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 52)) (Tropic.Pack.spot (Nat.pow 33 28))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 53)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 51)) (Tropic.Pack.spot (Nat.pow 33 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))))) (Tropic.Pack.spot (Nat.pow 33 53)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 43))))) (Tropic.Lin.plus _ _ _ _ _ q462 _ q467) 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) q471 :) :);
     have q474 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q435) q72 :); have q475 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q45 51 q43 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 43 q42 33 rfl rfl)
     (Classical.byContradiction q473) q474 (Tropic.Mag.twoMark q13 q350) :); have q476 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q397 _ q410) _ (Tropic.Mag.plus _ _ _ _ q436 _ q475) :); have q477 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q352 _ q382) _ (Tropic.Mag.plus _ _ _ _ q386 _ q476) :); have q478 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) _ _
     (Tropic.spot_intro q13 q45 7 q7 33 rfl rfl) q343 q65 _ q477 (@Tropic.checked q13 q45 _ 33 rfl rfl) :); have q479 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q478 q420) q424 :); have q480 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q479 q427) q428 :); (Tropic.Mag.finish _ _ q480 :) :); have q482 := (Tropic.Step.prod_right q13 x (Slot.nu s) q7 rfl (Classical.byContradiction q481) :); have q483 := (fun
     (q71 : ¬Tropic.Cmp q13 q14 q7 q15) => Tropic.Step.cmp_z _ _ _ _ q71 q482 :); have q484 := (Tropic.Op.impApp _ _ (@Scale.res_approx q5 q7) (Classical.byContradiction q483) :); have q485 := (@Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q28)
     (@Iff.refl _) q484 :); have q488 := (fun (q70 : Tropic.Cmp q13 q20 q21 q28) => have q486 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) _ _ (Tropic.spot_intro q13 q45 5 q15 33 rfl rfl) q485
     (Tropic.Step.cmp_link _ _ _ _ q70 q66) _ (@Tropic.Mag.plus q13 q45 _ _ q134 _ (@Tropic.Mag.weak q13 q45 _ q20 q21 _ (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) q28 _ (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) q70 q66 q140))
     (@Tropic.checked q13 q45 _ 33 rfl rfl) :); have q487 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q486 q143) q146 :); (Tropic.Mag.finish _ _ q487 :) :); have q489 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q13 q45 9 q28 33 rfl rfl) q488 :); have q494 := (fun (q19 : ¬Tropic.Cmp q13 q20 q21 q18) => have q490 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q45 26 q18 33 rfl rfl) q19 :);
     have q491 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q489 (Tropic.Pack.spot (Nat.pow 33 26)) q490 :); have q492 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 25)) q69 _ q491 :);
     (Tropic.Lin.finish q13 q45 false q21 false (Tropic.Pack.spot (Nat.pow 33 10)) (@Tropic.spot_intro q13 _ 10 q21 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17))
     (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 17))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 25)) (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 26)) (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 18))))))))) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.spot (Nat.pow 33 26)))))
     (Tropic.Lin.plus _ _ _ _ _ q60 _ q492) 0 (@Tropic.checked q13 q45 _ 33 rfl rfl) q66 :) :); have q495 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q494) q66 :); have q498 := (fun (q16 : ¬Tropic.Cmp q13 q14 q15 q18) =>
     have q496 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 26 q18 33 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 5 q15 33 rfl rfl) q16 q495 _ (@Tropic.Mag.plus q13 q45 _ _ q134 _ (@Tropic.Mag.weak q13 q45 _ q20 q21 _
     (Tropic.spot_intro q13 q45 10 q21 33 rfl rfl) q18 _ (Tropic.spot_intro q13 q45 26 q18 33 rfl rfl) (Classical.byContradiction q494) q66 q140)) (@Tropic.checked q13 q45 _ 33 rfl rfl) :); have q497 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q496 q143) q146 :); (Tropic.Mag.finish _ _ q497 :) :); have q500 := (fun (q11 : Tropic.Cmp q13 q14 q9 q15) => @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q18) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx q5 q9) q11) (Classical.byContradiction q498) :); have q501 := (Tropic.Step.prod_right q13 q35 (Slot.nu s) q9 rfl (Classical.byContradiction q481) :); (Tropic.Step.cmp_z _ _ _ _ q500 q501 :)
   exact Classical.byContradiction q502)

theorem vol (hm : z.Worn M) :
    (a.deck M).vol =ₐ[z.r.v] a.rent + (x - z.fare z.q i) * s.nu + z.index s M := by
  have e := a.shift hm z.worn_canon
  rw [z.index_canon a.live] at e
  rw [sub_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.r
   let q5 := Roof.fast (Settings.roof q3)
   let q6 := Scale.R.val (Bundle.vol (deck a M) q5)
   let q7 := Params.fare q2 q3.q (hnatCast i)
   let q8 := q7 * Slot.nu s
   let q9 := x * Slot.nu s - q8
   let q10 := Scale.R.val (rent a) + q9 + Scale.R.val (index z s M)
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Tropic.Step.two q13
   let q15 := q6 - q10
   let q16 := Scale.R.val (Bundle.vol (deck a Swatch.canon) q5)
   let q17 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q16 (@Scale.R.val q3.G 0)
   let q18 := q6 - Scale.R.val (index z s M) - q17
   let q19 := Tropic.Step.one q13
   let q20 := q16 - (Scale.R.val (rent a) + x * Slot.nu s - q7 * Slot.nu s)
   let q21 := Tropic.Step.zero q13
   let q22 : (Tropic.Basis q13) := { base := nat_lit 35, env := Tropic.fork q13 (nat_lit 8) (Tropic.fork q13 (nat_lit 3) (Tropic.fork q13 (nat_lit 1) (Tropic.fork q13 (nat_lit 0) (fun (h : ℕ) => q18) fun (h : ℕ) => q19) (Tropic.fork q13
                                       (nat_lit 2) (fun (h : ℕ) => q15) fun (h : ℕ) => q9)) (Tropic.fork q13 (nat_lit 5) (Tropic.fork q13 (nat_lit 4) (fun (h : ℕ) => q8) fun (h : ℕ) => x * Slot.nu s) (Tropic.fork q13 (nat_lit 6) (fun
                                       (h : ℕ) => Scale.R.val (rent a)) (Tropic.fork q13 (nat_lit 7) (fun (h : ℕ) => Scale.R.val (rent a) + q9) fun (h : ℕ) => Scale.R.val (index z s M))))) (Tropic.fork q13 (nat_lit 12) (Tropic.fork q13
     (nat_lit 10) (Tropic.fork q13 (nat_lit 9) (fun (h : ℕ) => q10) fun (h : ℕ) => q6) (Tropic.fork q13 (nat_lit 11) (fun (h : ℕ) => Scale.R.val (rent a) + x * Slot.nu s) fun (h : ℕ) => Scale.R.val
     (rent a) + x * Slot.nu s - q7 * Slot.nu s)) (Tropic.fork q13 (nat_lit 14) (Tropic.fork q13 (nat_lit 13) (fun (h : ℕ) => q20) fun (h : ℕ) => q16) (Tropic.fork q13 (nat_lit 15) (fun (h : ℕ) => q6 - Scale.R.val (index z s M))
     (Tropic.fork q13 (nat_lit 16) (fun (h : ℕ) => q17) fun (h : ℕ) => q21)))) }
   have q23 := Tropic.spot_intro q13 q22 5 (x * Slot.nu s) 35 rfl rfl
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q22 3 q9 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 4 q8 35 rfl rfl) _ _ q23 (Tropic.Op.subRow q13 (x * Slot.nu s) q8)
   have q25 := Tropic.spot_intro q13 q22 6 (Scale.R.val (rent a)) 35 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q25 _ _ (Tropic.spot_intro q13 q22 3 q9 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q22 7 _ 35 rfl rfl) rfl
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q26
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 9 q10 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 10 q6 35 rfl rfl) (Tropic.Op.subRow q13 q6 q10)
   have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzNeg q13 q22 _ (@Tropic.Lin.radd q13 q22 _ _ q25 _ _ q23 _ _ (@Tropic.spot_intro q13 q22 11 _ 35 rfl rfl) rfl))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q22 _ _ (@Tropic.spot_intro q13 q22 7 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q22 8 _ 35 rfl rfl) q10 _ (@Tropic.spot_intro q13 q22 9 q10 35 rfl rfl) rfl) _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q22 _ _ (@Tropic.spot_intro q13 q22 12 _ 35 rfl rfl) q8 _ (Tropic.spot_intro q13 q22 4 q8 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q22 11 _ 35 rfl rfl)
     (@Tropic.Op.subRow q13 _ q8)) _ (@Tropic.Lin.rzNeg q13 q22 _ (@Tropic.Lin.radd q13 q22 q20 _ (@Tropic.spot_intro q13 q22 13 q20 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q22 12 _ 35 rfl rfl) q16 _
     (@Tropic.spot_intro q13 q22 14 q16 35 rfl rfl) (@Tropic.Op.subRow q13 q16 _)))
   have q32 := Tropic.Lin.radd q13 q22 q17 (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.spot_intro q13 q22 16 q17 35 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.spot_intro q13 q22 17 q21 35 rfl rfl) q16 (Tropic.Pack.spot
     (Nat.pow 35 14)) (Tropic.spot_intro q13 q22 14 q16 35 rfl rfl) (Tropic.Op.subRow q13 q16 q21)
   have q33 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q13 q22 q18 _ (@Tropic.spot_intro q13 q22 0 q18 35 rfl rfl) q17 _ (Tropic.spot_intro q13 q22 16 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q22 15 _ 35 rfl rfl)
     (@Tropic.Op.subRow q13 _ q17))
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q22 _ (@Tropic.Lin.radd q13 q22 _ _ (@Tropic.spot_intro q13 q22 15 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q13 q22 8 _ 35 rfl rfl) q6 _ (Tropic.spot_intro q13 q22 10 q6 35 rfl rfl)
     (@Tropic.Op.subRow q13 q6 _))) _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q30) _ (Tropic.Lin.rzPlus _ _ _ q31 _ q34)
   have q36 := Tropic.Lin.ofGood _ _ false q15 true _ _ (Tropic.spot_intro q13 q22 17 q21 35 rfl rfl) rfl
   have q37 := Tropic.Lin.plus q13 q22 false q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))))))) (Tropic.Lin.ofZero _ _ false q15 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) q36
   have q41 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   let q42 := q3.bar
   have q43 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v q3.u) q42 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q44 := Tropic.Step.cmp_link q13 q4 q42 q19 (And.left q41) (Tropic.Step.cmp_z _ _ _ _ q43)
   have q46 := @Iff.mp _ (¬Tropic.Cmp q13 q4 q19 q20) (@Iff.refl _) (vol_canon a)
   have q49 := Tropic.checked q13 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) 35 rfl rfl
   have q58 := @Iff.mp _ (¬Tropic.Cmp q13 q4 q19 q18) (@Iff.refl _) e
   have q60 := Tropic.checked q13 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))))) 35 rfl rfl
   have q62 := fun (q1 : ¬AlmostEq q4 q6 q10) => have q40 := (fun (q39 : ¬Tropic.Cmp q13 q4 q19 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q40) q44 :);
     have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q22 1 q19 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) (Classical.byContradiction q40) q44 (Tropic.Mag.rootMark q13 q4) :); have q51 := (fun
     (q38 : Tropic.Cmp q13 q14 q15 q20) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 13 q20 35 rfl rfl) q38 q45 (Tropic.Mag.twoMark q13 q4) :);
     have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q22 13 q20 35 rfl rfl) _ _ (Tropic.spot_intro q13 q22 1 q19 35 rfl rfl) q46 (Tropic.Step.cmp_link _ _ _ _ q38 q45) _ (Tropic.Mag.plus _ _ _ _ q47 _ q48) q49 :);
     (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofSmall q13 q22 false q15 false q20 (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.spot_intro q13 q22 13 q20 35 rfl rfl) q51 :); have q56 := (fun
     (q11 : ¬Tropic.Cmp q13 q14 q15 q18) => have q53 := (Tropic.Lin.ofSmall q13 q22 false q15 false q18 (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.spot_intro q13 q22 0 q18 35 rfl rfl) q11 :); have q54 := (Tropic.Lin.plus q13 q22 false q15
     (Tropic.Pack.spot (Nat.pow 35 13)) q52 (Tropic.Pack.spot (Nat.pow 35 0)) q53 :); (Tropic.Lin.finish q13 q22 false q15 false (Tropic.Pack.spot (Nat.pow 35 2)) (@Tropic.spot_intro q13 _ 2 q15 35 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot
     (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 11)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16))
     (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 35 15))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q54) 0
     (@Tropic.checked q13 q22 _ 35 rfl rfl) q45 :) :); have q57 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q56) q45 :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q22 2 q15 35 rfl rfl) _ _
     (Tropic.spot_intro q13 q22 0 q18 35 rfl rfl) (Classical.byContradiction q56) q45 (Tropic.Mag.twoMark q13 q4) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q22 0 q18 35 rfl rfl) _ _
     (Tropic.spot_intro q13 q22 1 q19 35 rfl rfl) q58 q57 _ (Tropic.Mag.plus _ _ _ _ q47 _ q59) q60 :); (Tropic.Mag.finish _ _ q61 :)
   exact Classical.byContradiction q62)

omit a in
set_option maxHeartbeats 4000000 in
private theorem byCosts {a b c d v w : ℝˢ}
    (ec : a =ₐ[z.r.v] c + v) (ed : b =ₐ[z.r.v] d + w)
    (h : v =ₐ[z.G.v] w) (le : a ≤ₐ[z.h.v] b) :
    c ≤ₐ[z.r.v] d := by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := z.toSettings
                         let q3 := Scale.v q2.r
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := max (c - d) 0
                         let q8 := Tropic.Op.sub q6 q7 (Tropic.Step.zero q6)
                         let q9 := Tropic.Step.one q6
                         let q10 : (Tropic.Basis q6) := { base := 39, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => max (a - b) 0) (Tropic.fork q6 1 (fun h => q9) fun h => q7)) (Tropic.fork q6 3
                                                            (fun h => q8) (Tropic.fork q6 4 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6 (Scale.v q2.h)))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => c - d) (Tropic.fork q6 7
                                                            (fun h => d) fun h => c)) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 q7 (c - d)) (Tropic.fork q6 10 (fun h => Tropic.Step.zero q6) fun h => v)))) (Tropic.fork q6 17
                           (Tropic.fork q6 14 (Tropic.fork q6 12 (fun h => c + v) (Tropic.fork q6 13 (fun h => a - (c + v)) fun h => a)) (Tropic.fork q6 15 (fun h => w) (Tropic.fork q6 16 (fun h => d + w) fun h => b - (d + w))))
                           (Tropic.fork q6 20 (Tropic.fork q6 18 (fun h => b) (Tropic.fork q6 19 (fun h => v - w) fun h => a - b)) (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 (max (a - b) 0) (a - b)) (Tropic.fork q6 22 (fun h =>
                           Scale.v q2.G) fun h => Tropic.Step.cost q6 (Scale.v q2.G))))) }
                         have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 6 (c - d) 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 7 d 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 8 c 39 rfl rfl) (Tropic.Op.subRow q6 c d)
                         have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q10 9 _ 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 6 (c - d) 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) (Tropic.Op.subRow q6 q7 (c - d))
                         have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                         have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 c _ (Tropic.spot_intro q6 q10 8 c 39 rfl rfl) v _ (@Tropic.spot_intro q6 q10 11 v 39 rfl rfl) _ _
                           (@Tropic.spot_intro q6 q10 12 _ 39 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 12 _ 39 rfl rfl) a _
                           (@Tropic.spot_intro q6 q10 14 a 39 rfl rfl) (@Tropic.Op.subRow q6 a _)))
                         have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q8 _ (@Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 10 _ 39 rfl rfl) q7 _
                           (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) (@Tropic.Op.subRow q6 q7 _))) _ q14
                         have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 20 (a - b) 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 18 b 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 14 a 39 rfl rfl) (Tropic.Op.subRow q6 a b)
                         have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 21 _ 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 20 (a - b) 39 rfl rfl) _ _
                           (@Tropic.spot_intro q6 q10 0 _ 39 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                         have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 19 _ 39 rfl rfl) w _ (@Tropic.spot_intro q6 q10 15 w 39 rfl rfl) v _
                           (@Tropic.spot_intro q6 q10 11 v 39 rfl rfl) (@Tropic.Op.subRow q6 v w))) _ q17
                         have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.radd q6 q10 d _ (Tropic.spot_intro q6 q10 7 d 39 rfl rfl) w _ (@Tropic.spot_intro q6 q10 15 w 39 rfl rfl) _ _
                           (@Tropic.spot_intro q6 q10 16 _ 39 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 17 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 16 _ 39 rfl rfl) b _
                           (@Tropic.spot_intro q6 q10 18 b 39 rfl rfl) (@Tropic.Op.subRow q6 b _))) _ q18
                         have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q15) _ q19
                         have q21 := Tropic.spot_intro q6 q10 10 (Tropic.Step.zero q6) 39 rfl rfl
                         have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                         have q23 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q21 (Tropic.Step.of_zero _ _ false q22)
                         have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q20) (Tropic.Pack.spot (Nat.pow 39 10)) q23
                         have q26 := Tropic.Lin.ofZero _ _ false q7 _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q8 _ (@Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) _ _ q21 q7 _ (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl)
                           (@Tropic.Op.subRow q6 q7 _)))
                         have q32 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                         have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                         have q34 := Tropic.Step.cmp_link q6 q3 q2.bar q9 (And.left q32) (Tropic.Step.cmp_z _ _ _ _ q33)
                         have q40 := Tropic.spot_intro q6 q10 13 (a - (c + v)) 39 rfl rfl
                         let q45 := Tropic.Step.two q6
                         have q52 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 2)) 1))) 39 rfl rfl
                         have q60 := Tropic.spot_intro q6 q10 17 (b - (d + w)) 39 rfl rfl
                         have q67 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.G) q3) (Scale.v q2.h))
                         have q68 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q67)
                         have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Scale.v q2.h) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q32))
                         have q73 := Tropic.spot_intro q6 q10 4 (Scale.v q2.h) 39 rfl rfl
                         have q74 := Tropic.spot_intro q6 q10 5 (Tropic.Step.cost q6 (Scale.v q2.h)) 39 rfl rfl
                         have q75 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.G) q3) (Scale.v q2.h))
                         have q76 := Tropic.Mag.weak _ _ _ q45 _ _ q73 _ _ q74 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q72) q75
                         have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q10 _ _ _ (@Tropic.spot_intro q6 q10 5 _ 39 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q67)) _ q76
                         have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q10 _ _ (@Tropic.Mag.ofOne q6 q10 _ (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl))) _ q77
                         have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 4 _ 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q32))) q34 _ q78
                           (@Tropic.checked q6 q10 _ 39 rfl rfl)
                         have q80 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) (Scale.v q2.G) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q32))
                         have q81 := Tropic.Mag.weak _ _ _ q45 _ _ (@Tropic.spot_intro q6 q10 22 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 23 _ 39 rfl rfl) (@Tropic.Step.cost_lb q6 _) (Tropic.Step.cmp_z _ _ _ _ q80) q75
                         have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q10 _ _ _ (@Tropic.spot_intro q6 q10 23 _ 39 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q3 (Tropic.Mag.leftMark _ _ _ _ q67))) _ q81
                         have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q10 _ _ (@Tropic.Mag.ofOne q6 q10 _ (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl))) _ q82
                         have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 22 _ 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q32))) q34 _ q83
                           (@Tropic.checked q6 q10 _ 39 rfl rfl)
                         have q89 := Tropic.spot_intro q6 q10 0 (max (a - b) 0) 39 rfl rfl
                         have q90 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q10 21 _ 39 rfl rfl) (Tropic.Op.maxX q6 (a - b) (Tropic.Step.zero q6))
                         have q102 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Scale.v q2.h) q3)
                         have q104 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Scale.v q2.h) q3)
                         have q108 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q9 (max (a - b) 0)) (@Iff.refl _) le
                         have q109 := Tropic.checked q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))))) 39 rfl rfl
                         have q111 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q10 _ _ (@Tropic.Mag.ofOne q6 q10 _ (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl))) _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.marked q6 q10 _ _ _ q74
                           (@Tropic.Mag.leftMark q6 _ _ q3 q102)) _ (@Tropic.Mag.weak q6 q10 _ q45 _ _ q73 _ _ q74 (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q72) q104))
                         have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) _ _ q73 q72 q34 _ q111 (@Tropic.checked q6 q10 _ 39 rfl rfl)
                         have q114 := fun (q1 : ¬AlmostLE q3 c d) => have q31 := (fun (q30 : ¬Tropic.Cmp q6 q3 q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q31) q34 :); have q37 := (fun (q25 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q7 (c - d))) => have q27 := (Tropic.Op.maxComp q6 (c - d) (Tropic.Step.zero q6) q25 :);
                           have q28 := (Tropic.Lin.ofGood _ _ false q7 false _ _ (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 10))
                           (Tropic.Lin.ofGood _ _ false q7 false _ _ q21 rfl) (Tropic.Pack.spot (Nat.pow 39 3)) q28 :); (Tropic.Lin.finish q6 q10 false q7 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl)
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q6 q10 _ 39 rfl rfl) q35 :) :);
                           have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q6 q10 9 _ 39 rfl rfl) q38 :); have q44 := (fun
                           (q42 : Tropic.Good q6 false false q8) => Tropic.Lin.finish q6 q10 false q7 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot
                           (Nat.pow 39 3)))) (@Tropic.Lin.plus q6 q10 _ q7 _ q26 _ (@Tropic.Lin.plus q6 q10 _ q7 _ (Tropic.Lin.ofGood _ _ false q7 false _ _ q21 rfl) _ (@Tropic.Lin.ofGood q6 q10 _ q7 _ q8 _
                           (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) q42))) 0 (@Tropic.checked q6 q10 _ 39 rfl rfl) q35 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) _ _
                           (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) (Classical.byContradiction q31) q34 (Tropic.Mag.rootMark q6 q3) :); have q54 := (fun (q49 : ¬Tropic.Cmp q6 q45 q7 q8) =>
                           have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 10))
                           (Tropic.Lin.ofGood _ _ false q7 false _ _ q21 rfl) (Tropic.Pack.spot (Nat.pow 39 3)) q50 :); (Tropic.Lin.finish q6 q10 false q7 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl)
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q51) 0 q52 q35 :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) (Classical.byContradiction q54) q35 (Tropic.Mag.twoMark q6 q3) :); have q58 := (fun (q41 : Tropic.Promo q6 false q8
                           (a - (c + v))) => have q46 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q41) q44 :); have q48 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) _ _ q40
                           (Tropic.Step.promo_cmp _ _ _ _ q41) q44 (Tropic.Mag.twoMark q6 q3) :); have q56 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q48 _ q55) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q40 _ _
                           (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ec) q46 _ q56 (@Tropic.checked q6 q10 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Lin.plus _ _ _ _
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) q39 (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q40 q58) :); have q64 := (fun (q61 : Tropic.Promo q6 true q8 (b - (d + w))) =>
                           have q62 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q44 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) (@Iff.mp _ _
                           (@Iff.refl _) ed) q62 _ (@Tropic.Mag.plus q6 q10 q3 _ q47 _ (@Tropic.Mag.plus q6 q10 q3 _ (@Tropic.Mag.weak q6 q10 q3 q45 q8 _ (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) _ _ q60
                           (Tropic.Step.promo_cmp _ _ _ _ q61) q44 (Tropic.Mag.twoMark q6 q3)) _ q55)) (@Tropic.checked q6 q10 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) (Classical.byContradiction q31) q34 q68 :); have q86 := (fun (q65 : Tropic.Promo q6 false q8 (v - w)) =>
                           have q66 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.promo_cmp _ _ _ _ q65) q44 :); have q70 := (Tropic.Mag.plus _ _ _ _ q69 _ (@Tropic.Mag.plus q6 q10 _ _ (@Tropic.Mag.weak q6 q10 _ q45 q8 _
                           (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 19 (v - w) 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q65) q44 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q10 _ q45 q7 _
                           (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) q8 _ (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) (Classical.byContradiction q54) q35 (@Tropic.Mag.twoMark q6 _))) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q10 19 (v - w) 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q66 _ q70 (@Tropic.checked q6 q10 _ 39 rfl rfl) :);
                           have q85 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q79) q84 :); (Tropic.Mag.finish _ _ q85 :) :); have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q10 19
                           (v - w) 39 rfl rfl) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q60 q64) (Tropic.Pack.spot (Nat.pow 39 19)) q87 :);
                           have q98 := (fun (q93 : Tropic.Good q6 true true q8) => have q94 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q6 (c - d) (Tropic.Step.zero q6)) q93 :); have q95 := (Tropic.Lin.ofGood _ _ false q7 false _ _
                           (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Lin.ofGood _ _ false q7 false _ _ q21 rfl) (Tropic.Pack.spot
                           (Nat.pow 39 3)) q95 :); (Tropic.Lin.finish q6 q10 false q7 false (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 3))))
                           (Tropic.Lin.plus _ _ _ _ _ q26 _ q96) 0 q52 q35 :) :); have q100 := (fun (q4 : ¬Tropic.Promo q6 true q8 (max (a - b) 0)) => have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))
                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q89 q4) (Tropic.Pack.spot (Nat.pow 39 21)) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q24 _ q59) _ (Tropic.Lin.plus _ _ _ _ _ q88 _ q91) :);
                           (Tropic.Lin.finish q6 q10 true q8 true (Tropic.Pack.spot (Nat.pow 39 3)) (@Tropic.spot_intro q6 _ 3 q8 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 15)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 39 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 39 0))))))))) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.spot (Nat.pow 39 21))))) q92 0
                           (@Tropic.checked q6 q10 _ 39 rfl rfl) q98 :) :); have q101 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q100) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) (Classical.byContradiction q31) q34 (Tropic.Mag.rightMark _ _ _ _ q102) :); have q105 := (Tropic.Mag.weak _ _ _ q45 _ _
                           (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl) _ _ q89 q101 q44 q104 :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 2 q7 39 rfl rfl) _ _ (Tropic.spot_intro q6 q10 3 q8 39 rfl rfl)
                           (Classical.byContradiction q54) q35 q104 :); have q107 := (Tropic.Mag.plus _ _ _ _ q103 _ (Tropic.Mag.plus _ _ _ _ q105 _ q106) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ q89 _ _
                           (Tropic.spot_intro q6 q10 1 q9 39 rfl rfl) q108 (Tropic.Step.cmp_link _ q45 _ _ q101 q44) _ q107 q109 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q112) :)
                         exact Classical.byContradiction q114)

omit a in
private theorem spread {x y n k : ℝˢ} {G : Scale} (h : k =ₐ[G.v] y - x) (hn : G.Mod n) :
    x*n =ₐ[G.v] y*n - k*n := by
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := x * n - (y * n - k * n)
   let q7 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => k - (y - x)) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => n)
                                     fun h => (k - (y - x)) * n) (Tropic.fork q4 5 (fun h => y * n - k * n) fun h => k * n))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => y * n) (Tropic.fork q4 8 (fun h => x * n) fun h =>
     Tropic.Op.mul q4 n x)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Tropic.Op.mul q4 y n) fun h => Tropic.Op.mul q4 k n) (Tropic.fork q4 12 (fun h => Tropic.Op.mul q4 (k - (y - x)) n) fun h => Tropic.Op.mul q4 (y - x) n))) }
   have q8 := Tropic.spot_intro q4 q7 5 (y * n - k * n) 23 rfl rfl
   have q9 := Tropic.Lin.radd _ _ _ _ q8 _ _ (Tropic.spot_intro q4 q7 6 (k * n) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q7 7 (y * n) 23 rfl rfl) (Tropic.Op.subRow q4 (y * n) (k * n))
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 2 q6 23 rfl rfl) _ _ q8 _ _ (Tropic.spot_intro q4 q7 8 (x * n) 23 rfl rfl) (Tropic.Op.subRow q4 (x * n) (y * n - k * n))
   have q11 := Tropic.Lin.rzPlus _ _ _ q9 _ (Tropic.Lin.rzNeg _ _ _ q10)
   have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (k - (y - x))) (@Iff.refl _) h
   have q18 := Tropic.spot_intro q4 q7 0 (k - (y - x)) 23 rfl rfl
   have q19 := Tropic.spot_intro q4 q7 1 (Tropic.Step.one q4) 23 rfl rfl
   have q22 := Tropic.spot_intro q4 q7 9 (Tropic.Op.mul q4 n x) 23 rfl rfl
   have q23 := Tropic.Expand.root q4 x n (x * n) (Tropic.Op.mul q4 n x) rfl (Tropic.Expand.insComm q4 x n)
   have q24 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q4 q7 8 (x * n) 23 rfl rfl) _ _ q22 q23
   have q25 := Tropic.spot_intro q4 q7 10 (Tropic.Op.mul q4 y n) 23 rfl rfl
   have q26 := Tropic.Expand.root q4 y n (y * n) (Tropic.Op.mul q4 y n) rfl rfl
   have q27 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q4 q7 7 (y * n) 23 rfl rfl) _ _ q25 q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q27
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.req q4 q7 _ _ (Tropic.spot_intro q4 q7 6 (k * n) 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 11 _ 23 rfl rfl) (@Tropic.Expand.root q4 k n _ _ rfl rfl))) _
     (@Tropic.Lin.req q4 q7 _ _ (@Tropic.spot_intro q4 q7 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 12 _ 23 rfl rfl) (@Tropic.Expand.root q4 _ n _ _ rfl rfl))
   have q30 := Tropic.spot_intro q4 q7 13 (Tropic.Op.mul q4 (y - x) n) 23 rfl rfl
   have q31 := Tropic.Expand.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 y x) rfl (Tropic.Expand.insComm q4 x n)
   have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q22 _ _ q25 q31)
   have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 12 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 13 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 11 _ 23 rfl rfl) (@Tropic.Expand.sub q4 k _ _ n _ _
     (@Tropic.Op.subRow q4 k _) rfl rfl)) _ q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q11 _ q28) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q33)
   have q35 := Tropic.spot_intro q4 q7 4 ((k - (y - x)) * n) 23 rfl rfl
   have q42 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q19)
   have q44 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q42
   have q65 := fun (q1 : ¬AlmostEq (Scale.v G) (x * n) (y * n - k * n)) => have q14 := (fun (q13 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q16 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q38 := (fun (q21 : ¬Tropic.Cmp q4 q5 q6 ((k - (y - x)) * n)) => have q36 := (Tropic.Lin.plus q4 q7 false q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))))) (Tropic.Lin.ofZero _ _ false q6 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q35 q21) :);
     (Tropic.Lin.finish q4 q7 false q6 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q4 q7 2 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot
     (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
     (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) q36 0 (@Tropic.checked q4 q7 _ 23 rfl rfl) q16 :) :); have q41 := (fun (q20 : Tropic.Good q4 false false (k - (y - x))) =>
     have q39 := (Tropic.Step.prod_left q4 (k - (y - x)) n ((k - (y - x)) * n) rfl q20 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q16 q39 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _
     (Tropic.spot_intro q4 q7 2 q6 23 rfl rfl) (Classical.byContradiction q14) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q7 2 q6 23 rfl rfl) _ _ q35 (Classical.byContradiction q38) q16 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q7 _ _ (@Tropic.Mag.ofMul q4 q7 _ _ q18 n _
     (Tropic.spot_intro q4 q7 3 n 23 rfl rfl) _ _ q35 rfl (@Tropic.Step.cmp_link q4 q5 q6 _ (Classical.byContradiction q38) q16))) _ q46 :); have q50 := (fun (q17 : ¬Tropic.Good q4 false false n) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q7 3 n 23 rfl rfl) _ _ q19 hn q17 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q48 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q43) _ (Tropic.Mag.plus _ _ _ _ q45 _ q47) :);
     have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q19 q15 q41 _ q48 (@Tropic.checked q4 q7 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Step.prod_right q4 x n (x * n) rfl
     (Classical.byContradiction q50) :); have q52 := (fun (q12 : Tropic.Cmp q4 q5 q6 (x * n)) => Tropic.Step.cmp_link _ _ _ _ q12 q16 q51 :); have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q7 8
     (x * n) 23 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q53 :); have q56 := (Tropic.Step.prod_right q4 y n (y * n) rfl
     (Classical.byContradiction q50) :); have q57 := (fun (q55 : Tropic.Cmp q4 q5 q6 (y * n)) => Tropic.Step.cmp_link _ _ _ _ q55 q16 q56 :); have q58 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q7 7
     (y * n) 23 rfl rfl) q57 :); have q62 := (fun (q2 : ¬Tropic.Cmp q4 q5 q6 (k * n)) => have q59 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q7 6 (k * n) 23 rfl rfl) q2 :); have q60 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 7)) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q59 :); (Tropic.Lin.finish q4 q7 false q6 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q4 _ 2 q6 23 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q60) 0 (@Tropic.checked q4 q7 _ 23 rfl rfl) q16 :) :); have q63 := (Tropic.Step.prod_right q4 k n (k * n) rfl
     (Classical.byContradiction q50) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q16 q63 :)
   exact Classical.byContradiction q65)

set_option maxHeartbeats 4000000 in
theorem rent_mono (b : z.Ticket s y j) (h : x ≤ y) :
    a.rent ≤ₐ[z.r.v] b.rent := by
  let k := z.step z.q (y-x)
  have hk := z.step_approx z.q_mem (sub_nonneg.mpr h)
  have c : z.Ticket s x 0 := ⟨a.live,a.wide,z.seat_zero⟩
  have d : z.Ticket s y k := ⟨b.live,b.wide,by unfold k; (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := z.toParams
                                                          let q3 := q2.toSettings
                                                          let q4 := q3.q
                                                          let q5 := Params.step q2 q4 (y - x)
                                                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                          let q9 : (Hy ℤ) := hnatCast (Params.step q2 q4 (y - x))
                                                          let q10 := HPrime.log q4
                                                          let q11 := hintCast q9 * q10
                                                          let q12 : (Hy ℝ) := hnatCast q3.n
                                                          let q13 := q11 / q12
                                                          let q14 := Tropic.Step.one q8
                                                          let q15 : (Hy ℝ) := hintCast (hnatCast q5)
                                                          let q16 := Tropic.Op.inv q8 q12
                                                          have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q18 := Tropic.Op.inv q8 2
                                                          let q19 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Params.fare q2 q4 q9 - (y - x)) (Tropic.fork q8 1 (fun h => q14)
                                                                                             fun h => q15)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q16) fun h => q15 / q12) (Tropic.fork q8 5 (fun h => q10) fun h => q11)))
                                                                                             (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => q13) (Tropic.fork q8 8 (fun h => y - x) fun h => x)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h =>
                                                            y) fun h => 1 / 2) (Tropic.fork q8 12 (fun h => q18) fun h => Tropic.Op.sub q8 (1 / 2) q10))) }
                                                          have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 8 (y - x) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 9 x 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 10 y 19 rfl rfl)
                                                            (Tropic.Op.subRow q8 y x)
                                                          have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q19 0 _ 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 8 (y - x) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 7 q13 19 rfl rfl)
                                                            (Tropic.Op.subRow q8 q13 (y - x))
                                                          have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                                                          have q23 := And.left (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x _) c))
                                                          have q24 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q8 q19 9 x 19 rfl rfl) q23
                                                          have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q22) (Tropic.Pack.spot (Nat.pow 19 9)) q24
                                                          let q27 := Tropic.Step.two q8
                                                          have q28 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) (Scale.v q3.G) q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                          have q29 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) (Scale.v q3.G) q14 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q28)
                                                          let q31 := Scale.v (Params.d q2)
                                                          have q35 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q8 q14 2) (Tropic.Op.oneRow q8)
                                                          have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q19 11 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 12 q18 19 rfl rfl) _ _ q35
                                                          have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 13 _ 19 rfl rfl) q10 _ (Tropic.spot_intro q8 q19 5 q10 19 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q19 11 (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q8 _ q10))
                                                          have q39 := Tropic.spot_intro q8 q19 13 (Tropic.Op.sub q8 (1 / 2) q10) 19 rfl rfl
                                                          have q40 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (1 / 2) q10)) (Tropic.Op.leSub q8 (1 / 2) q10) (@And.left _ _ (@HPrime.log_bounds q4))
                                                          have q43 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                          have q45 := fun (q34 : ¬Tropic.Promo q8 true q18 q10) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 5 q10 19 rfl rfl) q34 :);
                                                            have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))
                                                            (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q39 q40) :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q37) _ q41 :);
                                                            (Tropic.Lin.finish q8 q19 true q18 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q8 q19 12 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q42 0 (@Tropic.checked q8 q19 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q43) :)
                                                          have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                                                          have q49 := fun (q47 : Tropic.Good q8 false false q18) => Tropic.Op.scalePos _ _ _ _ q43 (Tropic.Step.of_zero _ _ true q47)
                                                          have q56 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.sharp) q12 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                          have q58 := fun (q55 : Tropic.Good q8 false false q16) => have q57 := (Iff.mp (Tropic.Step.inv_good q8 q12 q16 rfl false false) q55 :); (Tropic.Step.cmp_z _ _ _ _ q56 q57 :)
                                                          have q62 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s y j) b))
                                                          have q66 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q19 12 q18 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl) _ _ q43
                                                          have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q19 _ q36 2) _ (@Tropic.Lin.rzTimes q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ q39 q10 _
                                                            (Tropic.spot_intro q8 q19 5 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 11 (1 / 2) 19 rfl rfl) (@Tropic.Op.subRow q8 _ q10)) 2)
                                                          have q68 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q67)
                                                          have q71 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (@Tropic.Lin.ofGood q8 q19 _ q14 _ _ _ q39 q40) 2
                                                          have q74 := fun (q65 : ¬Tropic.Cmp q8 q27 q14 q10) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 5 q10 19 rfl rfl) q65 :);
                                                            have q70 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q69 2 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ q68 _
                                                            (Tropic.Lin.plus _ _ _ _ _ q70 _ q71) :); (Tropic.Lin.finish q8 q19 true q14 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                         (Tropic.Pack.spot (Nat.pow 19 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                         (Nat.pow 19 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1))) 2) (Tropic.Pack.times
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 19 11)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) 2)
                                                                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) 2))) q72 0 (@Tropic.checked q8 q19 _ 19 rfl rfl)
                                                                                                         (Tropic.Step.pos_one q8) :)
                                                          have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q10 19 rfl rfl) (Classical.byContradiction q74) q29
                                                            (Tropic.Mag.twoMark q8 q31)
                                                          have q84 := fun (q82 : ¬Tropic.Good q8 true false q10) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q45) (Tropic.Step.sign_cover _ _ q82)
                                                          have q85 := Tropic.Step.prod_sign q8 q15 q10 q11 rfl false false (@And.left _ _ (@Params.fare_step_trigger q2 q4 _)) (Classical.byContradiction q84)
                                                          have q88 := fun (q86 : ¬Tropic.Good q8 true false q16) => @Iff.mp (q12 > 0) (¬Tropic.Good q8 true true q12) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q12) (@And.left _ _
                                                            (@Settings.on_n q3)) (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q12 q16 rfl _ _) (@Tropic.Step.sign_cover q8 q16 q86))
                                                          have q89 := Tropic.Step.prod_sign q8 q11 q16 q13 (Tropic.Op.divRow q8 q11 q12) false false q85 (Classical.byContradiction q88)
                                                          have q100 := Tropic.spot_intro q8 q19 0 (Params.fare q2 q4 q9 - (y - x)) 19 rfl rfl
                                                          have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q10 19 rfl rfl) (Classical.byContradiction q74) q29
                                                            (Tropic.Mag.twoMark q8 (Scale.v q3.G))
                                                          have q104 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.G) q14 (Params.fare q2 q4 q9 - (y - x))) (@Iff.refl _) hk
                                                          have q105 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 19 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))))) 19 rfl rfl
                                                          have q107 := fun (q1 : ¬Params.Seat q2 q5) => have q33 := (fun (q30 : Tropic.Good q8 false false q15) => Tropic.Step.cmp_z q8 q31 (q15 / q12) q14 q1
                                                            (@Tropic.Step.prod_left q8 q15 q16 _ (@Tropic.Op.divRow q8 q15 q12) q30) :); have q50 := (Tropic.Step.prod_nz q8 q15 q10 q11 rfl q33 (Tropic.Step.cmp_link _ q27 _ _ q46 q49) :);
                                                            have q51 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q10 19 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q19 6 q11 19 rfl rfl) rfl q50 :); have q52 := (Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q51) :); have q53 := (Tropic.Mag.plus _ _ _ _
                                                            (@Tropic.Mag.ofUnit q8 q19 _ _ (@Tropic.Mag.ofMul q8 q19 q15 _ (@Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) q16 _ (@Tropic.spot_intro q8 q19 3 q16 19 rfl rfl) _ _
                                                            (@Tropic.spot_intro q8 q19 4 _ 19 rfl rfl) (@Tropic.Op.divRow q8 q15 q12) (@Tropic.Step.cmp_z q8 _ _ q14 q1))) _ q52 :); have q54 := (Tropic.Mag.plus _ _ _ _
                                                            (@Tropic.Mag.ofUnit q8 q19 _ _ (@Tropic.Mag.ofOne q8 q19 _ (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl))) _ q53 :); have q59 := (Tropic.Step.prod_nz _ q11 _ q13
                                                            (Tropic.Op.divRow q8 q11 q12) q50 q58 :); have q60 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q19 6 q11 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 q16 19 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q19 7 q13 19 rfl rfl) (Tropic.Op.divRow q8 q11 q12) q59 :); have q61 := (Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q60) :); have q78 := (fun
                                                            (q26 : Tropic.Cmp q8 q27 q13 y) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 10 y 19 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl) q62
                                                            (Tropic.Step.cmp_link _ _ _ _ q26 q59) (Tropic.Mag.rootMark q8 q31) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 7 q13 19 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q19 10 y 19 rfl rfl) q26 q59 (Tropic.Mag.twoMark q8 q31) :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q63) _
                                                            (Tropic.Mag.plus _ _ _ _ q64 _ q75) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl) _ _
                                                            (@Tropic.spot_intro q8 q19 4 _ 19 rfl rfl) q1 q29 _ (Tropic.Mag.plus _ _ _ _ q54 _ q76) (@Tropic.checked q8 q19 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :);
                                                            have q79 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 10 y 19 rfl rfl) q78 :); have q91 := (fun (q81 : Tropic.Good q8 true true q13) =>
                                                            Tropic.Step.prod_nz _ q11 _ _ (Tropic.Op.divRow q8 q11 q12) q50 q58 (Tropic.Step.sign_zero _ _ q89 q81) :); have q93 := (fun (q6 : ¬Tropic.Promo q8 true q13
                                                            (Params.fare q2 q4 q9 - (y - x))) => have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q79 (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 19 0))) (@Tropic.Lin.ofNotPromo q8 q19 q13 _ _ _ (@Tropic.spot_intro q8 q19 0 _ 19 rfl rfl) q6) :); (Tropic.Lin.finish q8 q19 true q13 true (Tropic.Pack.spot
                                                            (Nat.pow 19 7)) (@Tropic.spot_intro q8 _ 7 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q80) 0 (@Tropic.checked q8 q19 _ 19 rfl rfl) q91 :) :);
                                                            have q94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :); have q95 := (Tropic.Mag.ofUnit _ _ (Scale.v q3.G) _ (@Tropic.Mag.ofMul q8 q19 q15 _
                                                            (Tropic.spot_intro q8 q19 2 q15 19 rfl rfl) q16 _ (Tropic.spot_intro q8 q19 3 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 4 _ 19 rfl rfl) (@Tropic.Op.divRow q8 q15 q12)
                                                            (@Tropic.Step.cmp_z q8 q31 _ q14 q1)) :); have q96 := (Tropic.Mag.strong _ _ (Scale.v q3.G) _ _ _ (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl) _ _
                                                            (@Tropic.spot_intro q8 q19 4 _ 19 rfl rfl) q1 q29 :); have q97 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q19 _ _ (@Tropic.Mag.ofOne q8 q19 _
                                                            (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q95 _ q96) :); have q98 := (Tropic.Mag.ofUnit _ _ (Scale.v q3.G) _ (Tropic.Mag.negUnit _ _ _ q51) :);
                                                            have q99 := (Tropic.Mag.ofUnit _ _ (Scale.v q3.G) _ (Tropic.Mag.negUnit _ _ _ q60) :); have q101 := (Tropic.Mag.weak _ _ _ q27 _ _
                                                            (Tropic.spot_intro q8 q19 7 q13 19 rfl rfl) _ _ q100 q94 q59 (Tropic.Mag.twoMark q8 (Scale.v q3.G)) :); have q103 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q99) _
                                                            (Tropic.Mag.plus _ _ _ _ q101 _ q102) :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ q100 _ _ (Tropic.spot_intro q8 q19 1 q14 19 rfl rfl) q104
                                                            (Tropic.Step.cmp_link _ q27 _ _ q94 q59) _ (Tropic.Mag.plus _ _ _ _ q97 _ q103) q105 :); (Tropic.Mag.finish _ _ q106 :)
                                                          exact Classical.byContradiction q107)⟩
  have zero : z.fare z.q (0:ℕˢ) = 0 := by rw [hnatCast_zero, z.fare_zero_exp]
  have ar := c.ascend d (by (suffices q0 : ∀ {y x : ℝ} (capture : ℕ) (capture_1 : Nat.Primes), 0 ≤ ⌈(y - x) * Nat.cast capture / Real.log (Nat.cast capture_1.val)⌉₊ from (by
                                set_option backward.isDefEq.respectTransparency false in
                                let q8 := z.toParams
                                let q11 := q8.q
                                have q33 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q31 := (fun
                                  (q2 : ShelfModel.Sample → ℝ) (q3 : Rep q1 y q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q29 := (fun
                                  (q4 : ShelfModel.Sample → ℝ) (q5 : Rep q1 x q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q4 q13 q5 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (@instSubHy._proof_1 ℝ Real.instSub y x) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (y - x) _ (fun i => q2 i - q4 i) (@Transfer.Prog.models_empty q1) q15 :);
                                  have q27 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 q8.n q6) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8.n _ q6 q16 q7 :); have q25 := (fun
                                  (q9 : ShelfModel.Sample → Nat.Primes) (q10 : Rep q1 q11 q9) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ q11 _ q9 q17 q10 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                  (Params.step._proof_1 q8 q11 (y - x)) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => ⌈(q2 i - q4 i) * Nat.cast (q6 i) / Real.log (Nat.cast
                                  (q9 i).val)⌉₊) q12 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => @q0 (q2 q22) (q4 q22) (q6 q22) (q9 q22) :);
                                  (Transfer.doneBase q1 _ (Transfer.finish _ _ q21 q23) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                  (@Transfer.tr_std q1 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q31 :)
                                exact Transfer.doneClose _ _ q33); clear x y a rent_mono b h k hk c d; intro y x capture capture); simp) (by
                                                   rw [zero]; unfold k; (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := z.toParams
                                                                         let q3 := q2.toSettings
                                                                         let q4 := Scale.v q3.sharp
                                                                         let q5 := q3.q
                                                                         let q6 : (Hy ℤ) := hnatCast (Params.step q2 q5 (y - x))
                                                                         let q7 := Params.fare q2 q5 q6
                                                                         let q8 := x + (q7 - 0)
                                                                         have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                                         let q12 := Tropic.Step.one q11
                                                                         have q13 := @Iff.mp _ (¬Tropic.Cmp q11 q4 (hnatCast q3.T) q12) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                                         have q15 := fun (q9 : Tropic.Good q11 false false (hnatCast q3.T ^ 4)) => have q14 := (@Iff.mp (Tropic.Good q11 false false (hnatCast q3.T ^ 4))
                                                                           (Tropic.Good q11 false false (hnatCast q3.T)) (@Tropic.Step.pow_zero_link q11 _ _ 3 rfl) q9 :); (Tropic.Step.cmp_z _ _ _ _ q13 q14 :)
                                                                         let q16 := Scale.v q3.u
                                                                         let q17 := Params.slotCap q2
                                                                         let q18 := Params.floorWide q2
                                                                         let q19 := Scale.v (Params.d q2)
                                                                         let q20 := Scale.v q3.r
                                                                         let q21 := Scale.v q3.h
                                                                         let q22 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11
                                                                           (Tropic.Mag.join q11 q4 q16) q17) q18) q19) q20) q21) (Scale.v q3.G)
                                                                         let q23 : (Hy ℝ) := hnatCast q3.n
                                                                         let q24 := q8 - y
                                                                         let q25 := max q24 0
                                                                         let q26 := HPrime.log q5
                                                                         let q27 := q26 / q23
                                                                         let q28 := q3.bar
                                                                         have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         let q30 := Tropic.Op.inv q11 2
                                                                         let q31 := hintCast q6 * q26 / q23
                                                                         let q32 := Tropic.Op.sub q11 q25 q24
                                                                         let q33 := Tropic.Op.sub q11 (max (y - x) 0) (y - x)
                                                                         let q34 := max (y - x) 0 + q27
                                                                         let q35 := Tropic.Op.sub q11 q25 (Tropic.Step.zero q11)
                                                                         let q36 : (Tropic.Basis q11) := { base := 31, env := Tropic.fork q11 19 (Tropic.fork q11 9 (Tropic.fork q11 4 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h =>
                                                                                                             hnatCast q3.T ^ 4) fun h => q23) (Tropic.fork q11 2 (fun h => q12) (Tropic.fork q11 3 (fun h => Tropic.Op.inv q11 q23) fun h =>
                                                                                                             q25))) (Tropic.fork q11 6 (Tropic.fork q11 5 (fun h => q26) fun h => q27) (Tropic.fork q11 7 (fun h => hnatCast q3.T)
                                                                                                             (Tropic.fork q11 8 (fun h => q17) fun h => Tropic.Step.cost q11 q17)))) (Tropic.fork q11 14 (Tropic.fork q11 11 (Tropic.fork q11 10
                                                                                                             (fun h => q18) fun h => Tropic.Step.cost q11 q18) (Tropic.fork q11 12 (fun h => q19) (Tropic.fork q11 13 (fun h =>
                                                                                                             Tropic.Step.cost q11 q19) fun h => q28))) (Tropic.fork q11 16 (Tropic.fork q11 15 (fun h => q21) fun h => Tropic.Step.cost q11 q21)
                                                                                                             (Tropic.fork q11 17 (fun h => Scale.v q3.G) (Tropic.fork q11 18 (fun h => Tropic.Step.cost q11 (Scale.v q3.G)) fun h =>
                                                                                                             Params.fare q2 q5 (hnatCast (Params.step q2 q5 (y - x))) - (y - x)))))) (Tropic.fork q11 29 (Tropic.fork q11 24 (Tropic.fork q11 21
                                                                           (Tropic.fork q11 20 (fun h => 1 / 2) fun h => q30) (Tropic.fork q11 22 (fun h => Tropic.Op.sub q11 (1 / 2) q26) (Tropic.fork q11 23 (fun h => q7 - 0) fun h =>
                                                                           Tropic.Step.zero q11))) (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => q31) fun h => x) (Tropic.fork q11 27 (fun h => q8) (Tropic.fork q11 28 (fun h => q24)
                                                                           fun h => y)))) (Tropic.fork q11 34 (Tropic.fork q11 31 (Tropic.fork q11 30 (fun h => q32) fun h => y - x) (Tropic.fork q11 32 (fun h => q33) (Tropic.fork q11 33
                                                                           (fun h => max (y - x) 0) fun h => q34))) (Tropic.fork q11 36 (Tropic.fork q11 35 (fun h => Tropic.Op.sub q11 q31 q34) fun h => q35) (Tropic.fork q11 37 (fun h =>
                                                                           Tropic.Op.sub q11 (y - x) q31) (Tropic.fork q11 38 (fun h => Tropic.Op.sub q11 x y) fun h => Tropic.Op.sub q11 (max (y - x) 0) (Tropic.Step.zero q11)))))) }
                                                                         have q37 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl)
                                                                         have q38 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q37) 4
                                                                         have q39 := @Iff.mp _ (¬Tropic.Cmp q11 q4 q23 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                                         have q40 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q36 1 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q36 3 _ 31 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q39)
                                                                         have q41 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q40)
                                                                         have q44 := @Iff.mp _ (¬Tropic.Cmp q11 q16 q28 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                         have q45 := Tropic.Step.cmp_link q11 q20 q28 q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q44)
                                                                         have q46 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q22 _ q21 (@Tropic.Mag.leftMark q11 q22 _ _ (@Tropic.Mag.rootMark q11 q22)))
                                                                         have q47 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q46)
                                                                         have q48 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q47)
                                                                         have q51 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q11 q12 2) (Tropic.Op.oneRow q11)
                                                                         have q52 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q36 20 (1 / 2) 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 21 q30 31 rfl rfl) _ _ q51
                                                                         have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.radd q11 q36 _ _ (@Tropic.spot_intro q11 q36 22 _ 31 rfl rfl) q26 _
                                                                           (Tropic.spot_intro q11 q36 5 q26 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 20 (1 / 2) 31 rfl rfl) (@Tropic.Op.subRow q11 _ q26))
                                                                         have q55 := Tropic.spot_intro q11 q36 22 (Tropic.Op.sub q11 (1 / 2) q26) 31 rfl rfl
                                                                         have q56 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (1 / 2) q26)) (Tropic.Op.leSub q11 (1 / 2) q26) (@And.left _ _ (@HPrime.log_bounds q5))
                                                                         have q59 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
                                                                         have q61 := fun (q50 : ¬Tropic.Promo q11 true q30 q26) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q36 5 q26 31 rfl rfl) q50 :);
                                                                           have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))
                                                                           (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q55 q56) :); have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q53) _ q57 :);
                                                                           (Tropic.Lin.finish q11 q36 true q30 true (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.spot_intro q11 q36 21 q30 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 21)) 1)))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))))) q58 0
                                                                              (@Tropic.checked q11 q36 _ 31 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q59) :)
                                                                         have q62 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61)
                                                                         have q65 := fun (q63 : Tropic.Good q11 false false q30) => Tropic.Op.scalePos _ _ _ _ q59 (Tropic.Step.of_zero _ _ true q63)
                                                                         let q66 := Tropic.Step.two q11
                                                                         have q69 := fun (q67 : Tropic.Good q11 false false (Tropic.Op.inv q11 q23)) => Tropic.Step.cmp_z _ _ _ _ q39 (@Iff.mp _ _
                                                                           (@Tropic.Step.inv_good q11 q23 _ rfl _ _) q67)
                                                                         have q70 := Tropic.Step.prod_nz q11 q26 (Tropic.Op.inv q11 q23) q27 (Tropic.Op.divRow q11 q26 q23) (Tropic.Step.cmp_link _ q66 _ _ q62 q65) q69
                                                                         have q71 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q36 5 q26 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q36 3 _ 31 rfl rfl) _ _
                                                                           (Tropic.spot_intro q11 q36 6 q27 31 rfl rfl) (Tropic.Op.divRow q11 q26 q23) q70
                                                                         have q74 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q47)
                                                                         have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q36 5 q26 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) (Settings.q_log q3)
                                                                           (Tropic.Step.cmp_link _ q66 _ _ q62 q65) q74
                                                                         have q76 := Tropic.Mag.ofUnit _ _ q22 _ (@Tropic.Mag.negUnit q11 q36 _ (@Tropic.Mag.ofPow q11 q36 _ _ (@Tropic.spot_intro q11 q36 7 _ 31 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q11 q36 0 _ 31 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q11 q4 _ q12 q13)))
                                                                         have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q36 _ (@Tropic.Lin.radd q11 q36 _ _ (@Tropic.spot_intro q11 q36 23 _ 31 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q11 q36 24 _ 31 rfl rfl) q31 _ (@Tropic.spot_intro q11 q36 25 q31 31 rfl rfl) (@Tropic.Op.subRow q11 q31 _))) _ (@Tropic.Lin.radd q11 q36 x _
                                                                           (@Tropic.spot_intro q11 q36 26 x 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q36 23 _ 31 rfl rfl) q8 _ (@Tropic.spot_intro q11 q36 27 q8 31 rfl rfl) rfl)
                                                                         have q79 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q36 30 q32 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 28 q24 31 rfl rfl) _ _
                                                                           (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) (Tropic.Op.subRow q11 q25 q24)
                                                                         have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q36 _ (@Tropic.Lin.radd q11 q36 q24 _ (@Tropic.spot_intro q11 q36 28 q24 31 rfl rfl) y _
                                                                           (@Tropic.spot_intro q11 q36 29 y 31 rfl rfl) q8 _ (@Tropic.spot_intro q11 q36 27 q8 31 rfl rfl) (@Tropic.Op.subRow q11 q8 y))) _ q79
                                                                         have q81 := Tropic.spot_intro q11 q36 33 (max (y - x) 0) 31 rfl rfl
                                                                         have q82 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q36 32 q33 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 31 (y - x) 31 rfl rfl) _ _ q81 (Tropic.Op.subRow q11
                                                                           (max (y - x) 0) (y - x))
                                                                         have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q36 _ (@Tropic.Lin.radd q11 q36 _ _ (@Tropic.spot_intro q11 q36 31 _ 31 rfl rfl) x _
                                                                           (@Tropic.spot_intro q11 q36 26 x 31 rfl rfl) y _ (@Tropic.spot_intro q11 q36 29 y 31 rfl rfl) (@Tropic.Op.subRow q11 y x))) _ q82
                                                                         have q84 := Tropic.Lin.rzPlus _ _ _ q83 _ (@Tropic.Lin.rzPlus q11 q36 _ (@Tropic.Lin.radd q11 q36 _ _ q81 q27 _ (Tropic.spot_intro q11 q36 6 q27 31 rfl rfl) q34 _
                                                                           (@Tropic.spot_intro q11 q36 34 q34 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q11 q36 _ _ (@Tropic.spot_intro q11 q36 35 _ 31 rfl rfl) q34 _
                                                                           (@Tropic.spot_intro q11 q36 34 q34 31 rfl rfl) q31 _ (@Tropic.spot_intro q11 q36 25 q31 31 rfl rfl) (@Tropic.Op.subRow q11 q31 q34)))
                                                                         have q85 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q78 _ q80) _ q84
                                                                         have q86 := Tropic.spot_intro q11 q36 24 (Tropic.Step.zero q11) 31 rfl rfl
                                                                         have q87 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q11)
                                                                         have q88 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ q86 (Tropic.Step.of_zero _ _ false q87)
                                                                         have q90 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q36 28 q24 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 29 y 31 rfl rfl) _ _
                                                                           (Tropic.spot_intro q11 q36 27 q8 31 rfl rfl) (Tropic.Op.subRow q11 q8 y)
                                                                         have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q36 _ (@Tropic.Lin.radd q11 q36 x _ (@Tropic.spot_intro q11 q36 26 x 31 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q11 q36 23 _ 31 rfl rfl) q8 _ (@Tropic.spot_intro q11 q36 27 q8 31 rfl rfl) rfl)) _ q90
                                                                         have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q36 _ _ (@Tropic.spot_intro q11 q36 23 _ 31 rfl rfl) _ _ q86 q31 _
                                                                           (@Tropic.spot_intro q11 q36 25 q31 31 rfl rfl) (@Tropic.Op.subRow q11 q31 _)) _ q91
                                                                         have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q36 _ (@Tropic.Lin.rzNeg q11 q36 _ q79) _ (@Tropic.Lin.radd q11 q36 q35 _
                                                                           (@Tropic.spot_intro q11 q36 36 q35 31 rfl rfl) _ _ q86 q25 _ (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) (@Tropic.Op.subRow q11 q25 _))) _
                                                                           (@Tropic.Lin.rzPlus q11 q36 _ (@Tropic.Lin.radd q11 q36 _ _ (Tropic.spot_intro q11 q36 31 (y - x) 31 rfl rfl) x _ (@Tropic.spot_intro q11 q36 26 x 31 rfl rfl) y _
                                                                           (Tropic.spot_intro q11 q36 29 y 31 rfl rfl) (@Tropic.Op.subRow q11 y x)) _ (@Tropic.Lin.radd q11 q36 _ _ (@Tropic.spot_intro q11 q36 37 _ 31 rfl rfl) q31 _
                                                                           (@Tropic.spot_intro q11 q36 25 q31 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 31 (y - x) 31 rfl rfl) (@Tropic.Op.subRow q11 _ q31)))
                                                                         have q94 := Tropic.Lin.ofZero _ _ true q32 _ (Tropic.Lin.rzPlus _ _ _ q92 _ q93)
                                                                         have q95 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ q86 (Tropic.Step.of_zero _ _ true q87)
                                                                         have q96 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) q95 2
                                                                         have q99 := @Iff.mp (y - x ≤ q7) (Tropic.Good q11 true true (Tropic.Op.sub q11 (y - x) q31)) (Tropic.Op.leSub q11 (y - x) q31) (@And.left _ _ (@And.right _ _
                                                                           (@Params.fare_step_trigger q2 q5 _)))
                                                                         have q100 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro q11 q36 37 _ 31 rfl rfl) q99
                                                                         have q107 := fun (q89 : ¬Tropic.Good q11 false false q32) => have q97 := (Tropic.Op.maxComp q11 q24 (Tropic.Step.zero q11) q89 :);
                                                                           have q98 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q11 q36 36 q35 31 rfl rfl) (Tropic.Step.of_zero _ q35 true q97) :);
                                                                           have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 36))) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 37))) q100 :);
                                                                           have q102 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q94 _ q96) _ q101 :); have q105 := (fun (q103 : Tropic.Good q11 true true q32) =>
                                                                           have q104 := (Tropic.Step.sign_zero _ q32 (Tropic.Op.maxX q11 q24 (Tropic.Step.zero q11)) q103 :); (q89 q104 :) :);
                                                                           (Tropic.Lin.finish q11 q36 true q32 true (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.spot_intro q11 q36 30 q32 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 31 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot
                                                                              (Nat.pow 31 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot
                                                                              (Nat.pow 31 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 36)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 37)) (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 31 31))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 31 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 37))))) q102 0 (@Tropic.checked q11 q36 _ 31 rfl rfl) q105 :)
                                                                         have q108 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q107)
                                                                         have q109 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q11 q36 30 q32 31 rfl rfl) q108
                                                                         have q110 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 24)) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))) q109
                                                                         have q111 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q85) _ q110
                                                                         have q115 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q36 _ (@Tropic.Lin.radd q11 q36 _ _ (@Tropic.spot_intro q11 q36 38 _ 31 rfl rfl) y _
                                                                           (Tropic.spot_intro q11 q36 29 y 31 rfl rfl) x _ (@Tropic.spot_intro q11 q36 26 x 31 rfl rfl) (@Tropic.Op.subRow q11 x y)) _ (@Tropic.Lin.radd q11 q36 _ _
                                                                           (Tropic.spot_intro q11 q36 31 (y - x) 31 rfl rfl) x _ (@Tropic.spot_intro q11 q36 26 x 31 rfl rfl) y _ (Tropic.spot_intro q11 q36 29 y 31 rfl rfl)
                                                                           (@Tropic.Op.subRow q11 y x))) _ (@Tropic.Lin.rzPlus q11 q36 _ (@Tropic.Lin.rzNeg q11 q36 _ q82) _ (@Tropic.Lin.radd q11 q36 _ _
                                                                           (@Tropic.spot_intro q11 q36 39 _ 31 rfl rfl) _ _ q86 _ _ q81 (@Tropic.Op.subRow q11 _ _)))
                                                                         have q116 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ q86 (Tropic.Step.of_zero _ _ true q87)
                                                                         have q117 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q115) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) q116
                                                                         have q118 := Tropic.spot_intro q11 q36 38 (Tropic.Op.sub q11 x y) 31 rfl rfl
                                                                         have q119 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 x y)) (Tropic.Op.leSub q11 x y) h
                                                                         have q120 := Tropic.spot_intro q11 q36 39 (Tropic.Op.sub q11 (max (y - x) 0) (Tropic.Step.zero q11)) 31 rfl rfl
                                                                         have q125 := Tropic.Op.maxX q11 (y - x) (Tropic.Step.zero q11)
                                                                         have q128 := fun (q114 : ¬Tropic.Good q11 false false q33) => have q121 := (Tropic.Op.maxComp q11 (y - x) (Tropic.Step.zero q11) q114 :);
                                                                           have q122 := (Tropic.Step.of_zero _ (Tropic.Op.sub q11 (max (y - x) 0) (Tropic.Step.zero q11)) true q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 38))) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q118 q119) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 39)))
                                                                           (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q120 q122) :); have q126 := (fun (q124 : Tropic.Good q11 true true q33) => q114 (Tropic.Step.sign_zero _ q33 q125 q124) :);
                                                                           (Tropic.Lin.finish q11 q36 true q33 true (Tropic.Pack.spot (Nat.pow 31 32)) (Tropic.spot_intro q11 q36 32 q33 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 38)) (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 31 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 31 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 32)) (Tropic.Pack.spot
                                                                              (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 39)) (Tropic.Pack.spot
                                                                              (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24)))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 39))))) (Tropic.Lin.plus _ _ _ _ _ q117 _ q123) 0
                                                                              (@Tropic.checked q11 q36 _ 31 rfl rfl) q126 :)
                                                                         have q133 := @Iff.mp (q7 ≤ q34) (Tropic.Good q11 true true (Tropic.Op.sub q11 q31 q34)) (Tropic.Op.leSub q11 q31 q34) (@And.right _ _ (@And.right _ _
                                                                           (@Params.fare_step_trigger q2 q5 _)))
                                                                         have q134 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q11 q36 35 _ 31 rfl rfl) q133
                                                                         have q138 := Tropic.Lin.ofZero _ _ true q35 _ (@Tropic.Lin.rzNeg q11 q36 _ (@Tropic.Lin.radd q11 q36 q35 _ (Tropic.spot_intro q11 q36 36 q35 31 rfl rfl) _ _ q86 q25 _
                                                                           (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) (@Tropic.Op.subRow q11 q25 _)))
                                                                         have q139 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ q86 (Tropic.Step.of_zero _ _ false q87)
                                                                         have q144 := Tropic.Lin.ofZero _ _ false q25 _ (@Tropic.Lin.rzNeg q11 q36 _ (@Tropic.Lin.radd q11 q36 q35 _ (Tropic.spot_intro q11 q36 36 q35 31 rfl rfl) _ _ q86 q25 _
                                                                           (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) (@Tropic.Op.subRow q11 q25 _)))
                                                                         have q145 := Tropic.Lin.ofGood _ _ false q25 false _ _ q86 rfl
                                                                         have q161 := Tropic.spot_intro q11 q36 0 (hnatCast q3.T ^ 4) 31 rfl rfl
                                                                         have q162 := Tropic.checked q11 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 4) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 31 1)) (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))
                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 7)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))))) 31 rfl rfl
                                                                         have q164 := @Iff.mp _ (¬Tropic.Cmp q11 q16 q17 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                         have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q37) _ (@Tropic.Mag.plus q11 q36 q22 _ (@Tropic.Mag.marked q11 q36 q22 q17 _
                                                                           (@Tropic.spot_intro q11 q36 9 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q22 _ q17 q47)) _ (@Tropic.Mag.weak q11 q36 q22 q66 q17 _
                                                                           (Tropic.spot_intro q11 q36 8 q17 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q36 9 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q17) (@Tropic.Step.cmp_z q11 q16 q17 q12 q164)
                                                                           (Tropic.Mag.twoMark q11 q22)))
                                                                         have q166 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 8 q17 31 rfl rfl) q164 q45 _ q165
                                                                           (@Tropic.checked q11 q36 _ 31 rfl rfl)
                                                                         have q167 := @Iff.mp _ (¬Tropic.Cmp q11 q17 q18 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                         have q168 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q36 11 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q22 _ q18 (Tropic.Mag.leftMark _ _ _ _ q46))
                                                                         have q169 := @Iff.mp _ (¬Tropic.Cmp q11 q16 q18 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                         have q170 := Tropic.Mag.weak _ _ _ q66 _ _ (Tropic.spot_intro q11 q36 10 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q36 11 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q18)
                                                                           (Tropic.Step.cmp_z _ _ _ _ q169) (Tropic.Mag.twoMark q11 q22)
                                                                         have q171 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q37) _ (Tropic.Mag.plus _ _ _ _ q168 _ q170)
                                                                         have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 10 q18 31 rfl rfl) q167 q45 _ q171
                                                                           (@Tropic.checked q11 q36 _ 31 rfl rfl)
                                                                         have q174 := @Iff.mp _ (¬Tropic.Cmp q11 q18 q19 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                         have q175 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q37) _ (@Tropic.Mag.plus q11 q36 q22 _ (@Tropic.Mag.marked q11 q36 q22 q19 _
                                                                           (@Tropic.spot_intro q11 q36 13 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q22 _ q19 q46)) _ (@Tropic.Mag.weak q11 q36 q22 q66 q19 _
                                                                           (Tropic.spot_intro q11 q36 12 q19 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q36 13 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q19)
                                                                           (@Tropic.Step.cmp_z q11 q18 q19 q12 q174) (Tropic.Mag.twoMark q11 q22)))
                                                                         have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 12 q19 31 rfl rfl) q174 q45 _ q175
                                                                           (@Tropic.checked q11 q36 _ 31 rfl rfl)
                                                                         have q177 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q22 _ q21 (@Tropic.Mag.leftMark q11 q22 _ _ (@Tropic.Mag.rootMark q11 q22)))
                                                                         have q178 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q36 14 q28 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) (@And.right _ _
                                                                           (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q44) q177
                                                                         have q179 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 14 q28 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                           (@And.right _ _ (@Params.gaps_d q2))) q45 _ q178 (@Tropic.checked q11 q36 _ 31 rfl rfl)
                                                                         have q181 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                         have q182 := @Iff.mp _ (¬Tropic.Cmp q11 q20 q21 q12) (@Iff.refl _) (And.left (And.right q181))
                                                                         have q183 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q36 16 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q22 _ q21 (@Tropic.Mag.leftMark q11 q22 _ _
                                                                           (@Tropic.Mag.rootMark q11 q22)))
                                                                         have q184 := Tropic.Mag.plus _ _ _ _ q183 _ (@Tropic.Mag.weak q11 q36 q22 q66 q21 _ (Tropic.spot_intro q11 q36 15 q21 31 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q11 q36 16 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q21) (@Tropic.Step.cmp_z q11 q20 q21 q12 q182) (Tropic.Mag.twoMark q11 q22))
                                                                         have q185 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q37) _ q184
                                                                         have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 15 q21 31 rfl rfl) q182 q45 _ q185
                                                                           (@Tropic.checked q11 q36 _ 31 rfl rfl)
                                                                         have q187 := Tropic.Mag.weak _ _ _ q66 _ _ (@Tropic.spot_intro q11 q36 17 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q36 18 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 _)
                                                                           (@Tropic.Step.cmp_z q11 q21 _ q12 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q181)))) (Tropic.Mag.twoMark q11 q22)
                                                                         have q188 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q36 q22 _ _ (@Tropic.spot_intro q11 q36 18 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q22 _ _
                                                                           (@Tropic.Mag.rootMark q11 q22))) _ q187
                                                                         have q189 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q37) _ q188
                                                                         have q190 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q36 17 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                           (@And.right _ _ (And.right q181))) q45 _ q189 (@Tropic.checked q11 q36 _ 31 rfl rfl)
                                                                         have q193 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q36 31 (y - x) 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 26 x 31 rfl rfl) _ _
                                                                           (Tropic.spot_intro q11 q36 29 y 31 rfl rfl) (Tropic.Op.subRow q11 y x)
                                                                         have q194 := Tropic.Lin.rzPlus _ _ _ q193 _ (@Tropic.Lin.rzNeg q11 q36 _ (@Tropic.Lin.radd q11 q36 _ _ (@Tropic.spot_intro q11 q36 19 _ 31 rfl rfl) _ _
                                                                           (Tropic.spot_intro q11 q36 31 (y - x) 31 rfl rfl) q31 _ (@Tropic.spot_intro q11 q36 25 q31 31 rfl rfl) (@Tropic.Op.subRow q11 q31 _)))
                                                                         have q195 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q36 _ q79) _ q194
                                                                         have q196 := Tropic.Lin.ofZero _ _ false q25 _ (Tropic.Lin.rzPlus _ _ _ q92 _ q195)
                                                                         have q197 := Tropic.Lin.plus _ _ _ _ _ q196 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Lin.ofGood _ _ false q25 true _ _ q86 rfl)
                                                                         have q209 := fun (q1 : ¬AlmostLE q4 q8 y) => have q43 := (fun (q42 : ¬Tropic.Cmp q11 q4 q12 q25) => q1 (@Iff.mpr _ _ (@Iff.refl _) q42) :);
                                                                           have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) _ _ (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl)
                                                                           (Classical.byContradiction q43) q45 q48 :); have q72 := (Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.ofUnit _ _ q22 _ q71) :); have q73 := (Tropic.Mag.plus _ _ _ _
                                                                           (Tropic.Mag.plus _ _ _ _ q38 _ q41) _ q72 :); have q113 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q45 :); have q130 := (fun
                                                                           (q112 : Tropic.Cmp q11 q66 q25 q33) => Tropic.Step.cmp_link _ _ _ _ q112 q113 (Classical.byContradiction q128) :);
                                                                           have q131 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q36 32 q33 31 rfl rfl) q130 :); have q149 := (fun (q143 : ¬Tropic.Cmp q11 q66 q25 q35) =>
                                                                           have q146 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q36 36 q35 31 rfl rfl) q143 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                           (Nat.pow 31 24)) q145 (Tropic.Pack.spot (Nat.pow 31 36)) q146 :); (Tropic.Lin.finish q11 q36 false q25 false (Tropic.Pack.spot (Nat.pow 31 4))
                                                                           (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 36))
                                                                           (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.spot
                                                                           (Nat.pow 31 36)))) (Tropic.Lin.plus _ _ _ _ _ q144 _ q147) 0 (@Tropic.checked q11 q36 _ 31 rfl rfl) q113 :) :); have q152 := (fun
                                                                           (q142 : Tropic.Good q11 true true q35) => have q150 := (Tropic.Step.sign_zero _ q35 (Tropic.Op.maxY q11 q24 (Tropic.Step.zero q11)) q142 :);
                                                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q113 q150 :) :); have q154 := (fun (q137 : ¬Tropic.Promo q11 true q35 q25) =>
                                                                           have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) q137 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                           (Nat.pow 31 24)) q139 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q140 :); (Tropic.Lin.finish q11 q36 true q35 true (Tropic.Pack.spot (Nat.pow 31 36))
                                                                           (Tropic.spot_intro q11 q36 36 q35 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 36))
                                                                           (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q141) 0 (@Tropic.checked q11 q36 _ 31 rfl rfl) q152 :) :);
                                                                           have q155 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q154) :); have q157 := (fun (q77 : ¬Tropic.Cmp q11 q66 q25 q27) =>
                                                                           have q132 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q36 6 q27 31 rfl rfl) q77 :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 6))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 35))) q134 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 32))) q131 _ q135 :); (Tropic.Lin.finish q11 q36 true q25 true (Tropic.Pack.spot (Nat.pow 31 4))
                                                                           (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31))
                                                                           (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 32))
                                                                           (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 31 33)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 34)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 31 35)) (Tropic.Pack.spot (Nat.pow 31 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 32))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 35)))))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q136) 0
                                                                           (@Tropic.checked q11 q36 _ 31 rfl rfl) q155 :) :); have q158 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) _ _
                                                                           (Tropic.spot_intro q11 q36 6 q27 31 rfl rfl) (Classical.byContradiction q157) q113 (Tropic.Mag.twoMark q11 q22) :); have q159 := (Tropic.Mag.plus _ _ _ _
                                                                           (@Tropic.Mag.times q11 q36 q22 _ (@Tropic.Mag.strong q11 q36 q22 q4 q12 _ (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q11 q36 7 _ 31 rfl rfl) q13 q45) 4) _ q158 :); have q160 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q76) _ q159 :);
                                                                           have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ q161 _ _ (Tropic.spot_intro q11 q36 1 q23 31 rfl rfl) q39 q15 _ (Tropic.Mag.plus _ _ _ _ q73 _ q160) q162 :);
                                                                           have q173 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q163 q166) q172 :); have q180 := (Tropic.Mag.joinOut _ _ _ _
                                                                           (Tropic.Mag.joinOut _ _ _ _ q173 q176) q179 :); have q191 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q180 q186) q190 :); have q200 := (fun
                                                                           (q198 : Tropic.Cmp q11 q66 q25 q32) => Tropic.Step.cmp_link _ _ _ _ q198 q113 (Classical.byContradiction q107) :);
                                                                           have q201 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q36 30 q32 31 rfl rfl) q200 :); have q205 := (fun (q192 : ¬Tropic.Cmp q11 q66 q25
                                                                           (Params.fare q2 q5 (hnatCast (Params.step q2 q5 (y - x))) - (y - x))) => have q202 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                           (@Tropic.spot_intro q11 q36 19 _ 31 rfl rfl) q192 :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 30)) q201 (Tropic.Pack.spot
                                                                           (Nat.pow 31 19)) q202 :); (Tropic.Lin.finish q11 q36 false q25 false (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.spot (Nat.pow 31 24)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26))
                                                                           (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28))
                                                                           (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 27)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))))))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 19))))
                                                                           (Tropic.Lin.plus _ _ _ _ _ q197 _ q203) 0 (@Tropic.checked q11 q36 _ 31 rfl rfl) q113 :) :); have q206 := (Tropic.Step.cmp_link _ _ _ _
                                                                           (Classical.byContradiction q205) q113 :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q36 19 _ 31 rfl rfl) _ _
                                                                           (Tropic.spot_intro q11 q36 2 q12 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hk) q206 _ (@Tropic.Mag.plus q11 q36 q22 _ q49 _ (@Tropic.Mag.weak q11 q36 q22 q66 q25 _
                                                                           (Tropic.spot_intro q11 q36 4 q25 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q36 19 _ 31 rfl rfl) (Classical.byContradiction q205) q113 (Tropic.Mag.twoMark q11 q22)))
                                                                           (@Tropic.checked q11 q36 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q191 q207) :)
                                                                         exact Classical.byContradiction q209)) z.worn_canon
  have le := ar.grade ⊤ ⊥
  rw [Hom.id_stop,Hom.id_pass] at le
  simp at le
  rw [a.rent_eq c,b.rent_eq d]
  have he : x*s.nu =ₐ[z.G.v] y*s.nu - z.fare z.q k * s.nu := spread hk (by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := z.toParams
                                                                            let q3 := q2.toSettings
                                                                            let q4 := q3.G
                                                                            have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                            have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                            let q8 := Scale.v q3.u
                                                                            let q9 := q3.bar
                                                                            let q10 := Tropic.Step.one q7
                                                                            have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                            let q12 := Scale.v q3.r
                                                                            have q13 := Tropic.Step.cmp_link q7 q12 q9 q10 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                            let q15 := Tropic.Step.zero q7
                                                                            have q17 := fun (q14 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q15 (Slot.t s))
                                                                              (Slot.t_pos s) (Tropic.Step.of_zero q7 (Slot.t s) true q14)
                                                                            let q19 := HB.ell (Slot.I s)
                                                                            have q21 := fun (q18 : Tropic.Good q7 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q15 q19) (HB.ell_pos (Slot.I s))
                                                                              (Tropic.Step.of_zero q7 q19 true q18)
                                                                            let q22 := Slot.t s * Slot.ell s
                                                                            have q23 := Tropic.Step.prod_nz q7 (Slot.t s) q19 q22 rfl q17 q21
                                                                            let q24 := HB.a (Slot.I s)
                                                                            let q25 := Tropic.Op.inv q7 q24
                                                                            let q26 := Slot.mu s / Slot.a s
                                                                            let q27 := HPrime.log q3.q
                                                                            let q28 := Params.slotCap q2
                                                                            let q29 := Tropic.Op.sub q7 (Slot.nu s) q26
                                                                            let q30 := Scale.v (Params.d q2)
                                                                            let q31 := Scale.v q3.h
                                                                            let q32 := Scale.v q4
                                                                            let q33 := Params.floorWide q2
                                                                            have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                            let q35 := Tropic.Op.sub q7 (1 / 2) q27
                                                                            let q36 := Slot.mu s / Slot.b s
                                                                            let q37 := Tropic.Op.sub q7 q36 (Slot.nu s)
                                                                            let q38 := HB.b (Slot.I s)
                                                                            let q39 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 14 (Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1
                                                                                                               (fun h => Slot.nu s) fun h => Slot.t s)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q19) fun h => q22) (Tropic.fork q7 5
                                                                                                               (fun h => q25) fun h => q26))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7 (fun h => q27) fun h =>
                                                                                                               Tropic.Step.cost q7 q28) (Tropic.fork q7 9 (fun h => q28) fun h => q29)) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q30)
                                                                                                               fun h => Tropic.Step.cost q7 q30) (Tropic.fork q7 13 (fun h => q9) fun h => q31)))) (Tropic.fork q7 22 (Tropic.fork q7 18
                                                                              (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Step.cost q7 q31) fun h => q32) (Tropic.fork q7 17 (fun h => Tropic.Step.cost q7 q32) fun h => q33))
                                                                              (Tropic.fork q7 20 (Tropic.fork q7 19 (fun h => Tropic.Step.cost q7 q33) fun h => Tropic.Op.inv q7 2) (Tropic.fork q7 21 (fun h => 1 / 2) fun h => q35)))
                                                                              (Tropic.fork q7 26 (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h => Tropic.Op.sub q7 q10 q19) fun h => Tropic.Op.sub q7 (Slot.t s) q28) (Tropic.fork q7 25
                                                                              (fun h => Tropic.Op.sub q7 q25 q28) fun h => q37)) (Tropic.fork q7 28 (Tropic.fork q7 27 (fun h => q36) fun h => Tropic.Op.sub q7 q38 q24) (Tropic.fork q7 29
                                                                              (fun h => q24) fun h => q38)))) }
                                                                            have q40 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q39 2 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 3 q19 27 rfl rfl) _ _
                                                                              (Tropic.spot_intro q7 q39 4 q22 27 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) q23
                                                                            let q41 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q32 q8) q30) q12) q31) q28) q33
                                                                            have q44 := fun (q42 : Tropic.Good q7 false false q25) => @Iff.mp (0 < q24) (¬Tropic.Good q7 true true q24) (Tropic.Op.ltNot q7 q15 q24) (HB.a_pos (Slot.I s))
                                                                              (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q24 q25 rfl _ _) (@Tropic.Step.of_zero q7 q25 _ q42))
                                                                            have q45 := Tropic.Step.prod_nz _ q22 _ q26 (Tropic.Op.divRow q7 q22 q24) q23 q44
                                                                            have q46 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q39 4 q22 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 5 q25 27 rfl rfl) _ _
                                                                              (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) (Tropic.Op.divRow q7 q22 q24) q45
                                                                            have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q40) _ (Tropic.Mag.ofUnit _ _ q41 _ q46)
                                                                            have q49 := Tropic.spot_intro q7 q39 20 (Tropic.Op.inv q7 2) 27 rfl rfl
                                                                            have q50 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                                            have q51 := Tropic.Lin.rscale _ _ _ _ q49 _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ q50
                                                                            have q52 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q10 2) (Tropic.Op.oneRow q7)
                                                                            have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q39 21 (1 / 2) 27 rfl rfl) _ _ q49 _ _ q52
                                                                            have q54 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.rzTimes _ _ _ q53 2)
                                                                            have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q39 _ (@Tropic.Lin.radd q7 q39 q35 _ (@Tropic.spot_intro q7 q39 22 q35 27 rfl rfl) q27 _
                                                                              (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 21 (1 / 2) 27 rfl rfl) (@Tropic.Op.subRow q7 _ q27)) 2) _ (@Tropic.Lin.rzNeg q7 q39 _
                                                                              (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 23 _ 27 rfl rfl) q19 _ (Tropic.spot_intro q7 q39 3 q19 27 rfl rfl) q10 _
                                                                              (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) (@Tropic.Op.subRow q7 q10 q19)))
                                                                            have q56 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
                                                                            have q59 := @Iff.mp _ (Tropic.Good q7 true true q35) (Tropic.Op.leSub q7 (1 / 2) q27) (@And.left _ _ (@HPrime.log_bounds _))
                                                                            have q60 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q39 22 q35 27 rfl rfl) q59
                                                                            have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) q60 2
                                                                            have q64 := fun (q62 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q10 q19)) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q7 q19 q10) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                              (@Tropic.Op.leSub q7 q10 q19) (@Tropic.Step.sign_cover q7 _ q62))
                                                                            have q65 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q7 q39 23 _ 27 rfl rfl) (Classical.byContradiction q64)
                                                                            have q66 := Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.spot (Nat.pow 27 23)) q65
                                                                            have q69 := fun (q48 : ¬Tropic.Promo q7 true q19 q27) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) q48 :);
                                                                              have q58 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q57 2 :); have q67 := (Tropic.Lin.plus _ _ _ _ _
                                                                              (Tropic.Lin.plus _ _ _ _ _ q56 _ q58) _ q66 :);
                                                                              (Tropic.Lin.finish q7 q39 true q19 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q39 3 q19 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                 (Tropic.Pack.spot (Nat.pow 27 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 21)) 1) (Tropic.Pack.swap
                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                 (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))))
                                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 27 22))) 2) (Tropic.Pack.spot (Nat.pow 27 23)))) q67 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q15 q19) (HB.ell_pos
                                                                              (Slot.I s))) :)
                                                                            have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
                                                                            let q71 := Tropic.Step.two q7
                                                                            have q72 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q41 _ q28 (@Tropic.Mag.leftMark q7 q41 _ q33 (@Tropic.Mag.rootMark q7 q41)))
                                                                            have q73 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q72)
                                                                            have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) (Settings.q_log q3)
                                                                              (Tropic.Step.cmp_link _ q71 _ _ q70 q21) (Tropic.Mag.rightMark _ _ _ _ q73)
                                                                            have q75 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 8 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q41 _ q28 (@Tropic.Mag.leftMark q7 q41 _ q33
                                                                              (@Tropic.Mag.rootMark q7 q41)))
                                                                            have q76 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q28 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                            have q77 := Tropic.Mag.weak _ _ _ q71 _ _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 8 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q28)
                                                                              (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q7 q41)
                                                                            have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q75 2) _ (Tropic.Mag.times _ _ _ _ q77 2)
                                                                            have q79 := Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q74 _ q78)
                                                                            have q80 := Tropic.Mag.weak _ _ _ q71 _ _ (Tropic.spot_intro q7 q39 3 q19 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) q70 q21
                                                                              (Tropic.Mag.twoMark q7 q41)
                                                                            have q81 := Tropic.spot_intro q7 q39 1 (Slot.nu s) 27 rfl rfl
                                                                            have q83 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q29 _ (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) q26 _
                                                                              (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) _ _ q81 (@Tropic.Op.subRow q7 _ q26)))
                                                                            have q88 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s y k) d))
                                                                            have q89 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q28)) (Tropic.Op.leSub q7 (Slot.t s) q28) q88
                                                                            have q90 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q7 q39 24 _ 27 rfl rfl) q89
                                                                            have q94 := fun (q86 : ¬Tropic.Promo q7 true (Slot.t s) q28) => have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q86 :);
                                                                              have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) q90 :);
                                                                              have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q39 _ _ _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 24 _ 27 rfl rfl) q28 _
                                                                              (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 2 (Slot.t s) 27 rfl rfl) (@Tropic.Op.subRow q7 _ q28))) _ q91 :);
                                                                              (Tropic.Lin.finish q7 q39 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q7 q39 2 (Slot.t s) 27 rfl rfl) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))))) q92 0
                                                                                 (@Tropic.checked q7 q39 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s)) :)
                                                                            have q95 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94)
                                                                            have q96 := Tropic.Mag.weak _ _ _ q71 _ _ (Tropic.spot_intro q7 q39 2 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q95 q17
                                                                              (Tropic.Mag.twoMark q7 q41)
                                                                            have q99 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s y k) d))
                                                                            have q100 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q25 q28)) (Tropic.Op.leSub q7 q25 q28) q99
                                                                            have q101 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q7 q39 25 _ 27 rfl rfl) q100
                                                                            have q106 := fun (q104 : Tropic.Good q7 true true q25) => @Iff.mp (0 < q24) (¬Tropic.Good q7 true true q24) (Tropic.Op.ltNot q7 q15 q24) (HB.a_pos (Slot.I s))
                                                                              (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q24 q25 rfl _ _) q104)
                                                                            have q108 := fun (q97 : ¬Tropic.Cmp q7 q71 q25 q28) => have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q97 :);
                                                                              have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) q101 :);
                                                                              have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q39 _ q25 _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 25 _ 27 rfl rfl) q28 _
                                                                              (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q25 _ (Tropic.spot_intro q7 q39 5 q25 27 rfl rfl) (@Tropic.Op.subRow q7 q25 q28))) _ q102 :);
                                                                              (Tropic.Lin.finish q7 q39 true q25 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q7 q39 5 q25 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))) q103 0
                                                                                 (@Tropic.checked q7 q39 _ 27 rfl rfl) q106 :)
                                                                            have q109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 5 q25 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl)
                                                                              (Classical.byContradiction q108) q44 (Tropic.Mag.twoMark q7 q41)
                                                                            have q114 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl)
                                                                            have q115 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q41 _ q30 (Tropic.Mag.leftMark _ _ _ _ q72))
                                                                            have q116 := @Iff.mp _ (¬Tropic.Cmp q7 q33 q30 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                            have q117 := Tropic.Mag.weak _ _ _ q71 _ _ (Tropic.spot_intro q7 q39 11 q30 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 12 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q30)
                                                                              (Tropic.Step.cmp_z _ _ _ _ q116) (Tropic.Mag.twoMark q7 q41)
                                                                            have q118 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q114) _ (Tropic.Mag.plus _ _ _ _ q115 _ q117)
                                                                            have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 11 q30 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                              (@And.left _ _ (@Params.gaps_d q2))) q13 _ q118 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                                                                            have q120 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 13 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) (And.left q5)
                                                                              (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q7 q41 _ q12 q72)
                                                                            have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 13 q9 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                              (@And.right _ _ (@Params.gaps_d q2))) q13 _ q120 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                                                                            have q123 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q41 _ q28 (@Tropic.Mag.leftMark q7 q41 _ q33 (@Tropic.Mag.rootMark q7 q41)))
                                                                            have q124 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 15 _ 27 rfl rfl) q123
                                                                            have q125 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q31 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                                                            have q126 := Tropic.Mag.weak _ _ _ q71 _ _ (Tropic.spot_intro q7 q39 14 q31 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 15 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q31)
                                                                              (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q7 q41)
                                                                            have q127 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q114) _ (Tropic.Mag.plus _ _ _ _ q124 _ q126)
                                                                            have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 14 q31 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                              (@And.left _ _ (@And.right _ _ q5))) q13 _ q127 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                                                                            have q129 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 17 _ 27 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q73)
                                                                            have q130 := @Iff.mp _ (¬Tropic.Cmp q7 q31 q32 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                                                                            have q131 := Tropic.Mag.weak _ _ _ q71 _ _ (Tropic.spot_intro q7 q39 16 q32 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 17 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q32)
                                                                              (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.twoMark q7 q41)
                                                                            have q132 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q114) _ (Tropic.Mag.plus _ _ _ _ q129 _ q131)
                                                                            have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 16 q32 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                              (@And.right _ _ (@And.right _ _ q5))) q13 _ q132 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                                                                            have q135 := @Iff.mp _ (¬Tropic.Cmp q7 q28 q33 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                            have q136 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 19 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q41 _ q33 (@Tropic.Mag.rootMark q7 q41))
                                                                            have q137 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q33 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                            have q138 := Tropic.Mag.weak _ _ _ q71 _ _ (Tropic.spot_intro q7 q39 18 q33 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 19 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q33)
                                                                              (Tropic.Step.cmp_z _ _ _ _ q137) (Tropic.Mag.twoMark q7 q41)
                                                                            have q139 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q114) _ (Tropic.Mag.plus _ _ _ _ q136 _ q138)
                                                                            have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 18 q33 27 rfl rfl) q135 q13 _ q139
                                                                              (@Tropic.checked q7 q39 _ 27 rfl rfl)
                                                                            have q150 := Tropic.Lin.ofZero _ _ true q29 _ (@Tropic.Lin.rzPlus q7 q39 _ (@Tropic.Lin.radd q7 q39 q37 _
                                                                              (@Tropic.spot_intro q7 q39 26 q37 27 rfl rfl) _ _ q81 q36 _ (@Tropic.spot_intro q7 q39 27 q36 27 rfl rfl) (@Tropic.Op.subRow q7 q36 _)) _
                                                                              (@Tropic.Lin.radd q7 q39 q29 _ (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) q26 _ (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) _ _ q81
                                                                              (@Tropic.Op.subRow q7 _ q26)))
                                                                            have q154 := fun (q152 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q15 (Slot.t s))
                                                                              (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q152)
                                                                            have q157 := fun (q155 : ¬Tropic.Good q7 true false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q15 q19) (HB.ell_pos (Slot.I s))
                                                                              (Tropic.Step.sign_cover _ _ q155)
                                                                            have q158 := Tropic.Step.prod_sign q7 (Slot.t s) q19 q22 rfl false false (Classical.byContradiction q154) (Classical.byContradiction q157)
                                                                            let q159 := Tropic.Op.inv q7 q38
                                                                            have q161 := Tropic.Lin.ofZero _ _ true q38 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 28 _ 27 rfl rfl) q24 _
                                                                              (@Tropic.spot_intro q7 q39 29 q24 27 rfl rfl) q38 _ (Tropic.spot_intro q7 q39 30 q38 27 rfl rfl) (@Tropic.Op.subRow q7 q38 q24)))
                                                                            have q164 := fun (q162 : ¬Tropic.Good q7 true false q25) => @Iff.mp (0 < q24) (¬Tropic.Good q7 true true q24) (Tropic.Op.ltNot q7 q15 q24) (HB.a_pos (Slot.I s))
                                                                              (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q24 q25 rfl _ _) (@Tropic.Step.sign_cover q7 q25 q162))
                                                                            have q165 := Iff.mp (Tropic.Step.inv_good q7 q24 q25 rfl true false) (Classical.byContradiction q164)
                                                                            have q166 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q7 q39 29 q24 27 rfl rfl) q165
                                                                            have q169 := fun (q167 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q38 q24)) => Iff.mp (Tropic.Op.ltNot q7 q24 q38) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                              (@Tropic.Op.leSub q7 q38 q24) (@Tropic.Step.sign_cover q7 _ q167))
                                                                            have q170 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (@Tropic.spot_intro q7 q39 28 _ 27 rfl rfl) (Classical.byContradiction q169)
                                                                            have q171 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 29)) q166 (Tropic.Pack.spot (Nat.pow 27 28)) q170
                                                                            have q173 := fun (q160 : ¬Tropic.Good q7 true false q38) => Tropic.Lin.finish q7 q39 true q38 false (Tropic.Pack.spot (Nat.pow 27 30))
                                                                              (Tropic.spot_intro q7 q39 30 q38 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28))
                                                                              (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot
                                                                              (Nat.pow 27 28)))) (Tropic.Lin.plus _ _ _ _ _ q161 _ q171) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) q160
                                                                            have q174 := Iff.mpr (Tropic.Step.inv_good q7 q38 q159 rfl true false) (Classical.byContradiction q173)
                                                                            have q175 := Tropic.Step.prod_sign q7 q22 q159 q36 (Tropic.Op.divRow q7 q22 q38) false false q158 q174
                                                                            have q176 := fun (q151 : Tropic.Promo q7 false q29 q36) => Tropic.Step.promo_sign _ _ _ _ q151 q175
                                                                            have q177 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 27 q36 27 rfl rfl) q176
                                                                            have q178 := Tropic.Lin.plus _ _ _ _ _ q150 (Tropic.Pack.spot (Nat.pow 27 27)) q177
                                                                            have q179 := @Iff.mp _ (Tropic.Good q7 true true q37) (Tropic.Op.leSub q7 q36 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                                                            have q180 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q7 q39 26 q37 27 rfl rfl) q179
                                                                            have q193 := Tropic.checked q7 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))))) 27 rfl rfl
                                                                            have q198 := fun (q1 : ¬Scale.Mod q4 (Slot.nu s)) => have q142 := (fun (q84 : Tropic.Cmp q7 q71 (Slot.nu s) q26) => have q85 := (Tropic.Mag.weak _ _ _ _ _ _ q81 _ _
                                                                              (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) q84 (Tropic.Step.cmp_z q7 q32 (Slot.nu s) q10 q1) (Tropic.Mag.twoMark q7 q41) :);
                                                                              have q110 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q96 _ q109) :); have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q39 q41 _
                                                                              (Tropic.Mag.times _ _ _ _ q77 2) _ q80) _ q110 :); have q112 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q39 q41 _ q47 _ (@Tropic.Mag.plus q7 q39 q41 _ q74 _
                                                                              (Tropic.Mag.times _ _ _ _ q75 2))) _ q111 :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ q81 q1 q13 _ q112
                                                                              (@Tropic.checked q7 q39 _ 27 rfl rfl) :); have q122 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q113 q119) q121 :);
                                                                              have q134 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q122 q128) q133 :); have q141 := (Tropic.Mag.joinOut _ _ _ _
                                                                              (Tropic.Mag.joinOut _ _ _ _ q134 q140) (@Tropic.Mag.forceOut q7 q39 q41 q33 q10 _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) q30 _
                                                                              (Tropic.spot_intro q7 q39 11 q30 27 rfl rfl) q116 q13 _ q118 (@Tropic.checked q7 q39 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q141 :) :);
                                                                              have q143 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) q142 :); have q147 := (fun (q82 : ¬Tropic.Cmp q7 q71
                                                                              (Slot.nu s) q29) => have q144 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) q82 :);
                                                                              have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 6)) q143 (Tropic.Pack.spot (Nat.pow 27 10)) q144 :); (Tropic.Lin.finish q7 q39 false
                                                                              (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 27 1)) q81 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10))
                                                                              (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                                                              (Nat.pow 27 10)))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q145) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) (Tropic.Step.cmp_z q7 q32 (Slot.nu s) q10 q1) :) :);
                                                                              have q148 := (Tropic.Mag.weak _ _ _ _ _ _ q81 _ _ (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) (Classical.byContradiction q147) (Tropic.Step.cmp_z q7 q32
                                                                              (Slot.nu s) q10 q1) (Tropic.Mag.twoMark q7 q41) :); have q186 := (fun (q183 : Tropic.Good q7 true false q29) => have q184 := (Tropic.Step.sign_zero _ _ q183
                                                                              (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q26) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q147)
                                                                              (Tropic.Step.cmp_z q7 q32 (Slot.nu s) q10 q1) q184 :) :); have q188 := (fun (q149 : ¬Tropic.Cmp q7 q71 q29 q26) =>
                                                                              have q181 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) q149 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 27 26))) q180 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q181 :); (Tropic.Lin.finish q7 q39 true q29 false (Tropic.Pack.spot
                                                                              (Nat.pow 27 10)) (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.spot (Nat.pow 27 27)))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q178 _ q182) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) q186 :) :); have q189 := (Tropic.Step.cmp_link _ _ _ _
                                                                              (Classical.byContradiction q147) (Tropic.Step.cmp_z q7 q32 (Slot.nu s) q10 q1) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                              (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) (Classical.byContradiction q188) q189 (Tropic.Mag.twoMark q7 q41) :);
                                                                              have q191 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q109 _ q190) :); have q192 := (Tropic.Mag.plus _ _ _ _
                                                                              (Tropic.Mag.plus _ _ _ _ q80 _ q148) _ q191 :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ q81 q1 q13 _
                                                                              (Tropic.Mag.plus _ _ _ _ q79 _ q192) q193 :); have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q194 q119) q121 :);
                                                                              have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q195 q128) q133 :); have q197 := (Tropic.Mag.joinOut _ _ _ _
                                                                              (Tropic.Mag.joinOut _ _ _ _ q196 q140) (@Tropic.Mag.forceOut q7 q39 q41 q33 q10 _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) q30 _
                                                                              (Tropic.spot_intro q7 q39 11 q30 27 rfl rfl) q116 q13 _ q118 (@Tropic.checked q7 q39 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q197 :)
                                                                            exact Classical.byContradiction q198))
  have ec := c.vol_canon
  rw [zero, zero_mul, sub_zero] at ec
  have ed := d.vol_canon
  rw [add_sub_assoc] at ed
  exact byCosts (z := z) ec ed he le

set_option maxHeartbeats 4000000 in
theorem rent_lower : -(s.mu * s.nu) ≤ₐ[z.r.v] a.rent := by
  let k := z.step z.q (x-s.mu)
  have hk := z.step_approx z.q_mem (show 0 ≤ x-s.mu by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                        let q4 := z.toParams
                                                        let q5 := Params.slotCap q4
                                                        let q6 := Params.floorWide q4
                                                        let q7 := Tropic.Step.one q3
                                                        have q8 := @Iff.mp _ (¬Tropic.Cmp q3 q5 q6 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap _)))
                                                        let q9 := Tropic.Step.two q3
                                                        let q10 := q4.toSettings
                                                        let q11 := Scale.v q10.G
                                                        have q12 := @Iff.mp _ (¬Tropic.Cmp q3 q9 q11 q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                        have q13 := Tropic.Step.cmp_link q3 (Scale.v q10.sharp) q11 q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                        let q15 := Tropic.Step.zero q3
                                                        have q17 := fun (q14 : Tropic.Good q3 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q3 true true (Slot.t s)) (Tropic.Op.ltNot q3 q15 (Slot.t s)) (Slot.t_pos s)
                                                          (Tropic.Step.of_zero q3 (Slot.t s) true q14)
                                                        let q19 := HB.ell (Slot.I s)
                                                        have q21 := fun (q18 : Tropic.Good q3 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q3 true true q19) (Tropic.Op.ltNot q3 q15 q19) (HB.ell_pos (Slot.I s))
                                                          (Tropic.Step.of_zero q3 q19 true q18)
                                                        let q22 := Slot.t s * Slot.ell s
                                                        have q23 := Tropic.Step.prod_nz q3 (Slot.t s) q19 q22 rfl q17 q21
                                                        let q24 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                                        let q25 := Tropic.Op.sub q3 q6 q7
                                                        let q26 := Tropic.Op.sub q3 q7 q19
                                                        have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q28 := Tropic.Op.sub q3 (Scale.v ⊥) q24
                                                        let q29 : (Tropic.Basis q3) := { base := 23, env := Tropic.fork q3 8 (Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q6) (Tropic.fork q3 2 (fun h =>
                                                                                           Slot.t s) fun h => q19)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q22) fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 6 (fun h => q5)
                                                                                           (Tropic.fork q3 7 (fun h => q24) fun h => q25)))) (Tropic.fork q3 12 (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q26) fun h => 2)
                                                          (Tropic.fork q3 11 (fun h => Tropic.Op.sub q3 (Scale.v ⊥) 2) fun h => Scale.v ⊥)) (Tropic.fork q3 14 (Tropic.fork q3 13 (fun h => q28) fun h => x - Slot.mu s) (Tropic.fork q3 15
                                                          (fun h => x) (Tropic.fork q3 16 (fun h => Tropic.Op.sub q3 q6 x) fun h => Tropic.Op.sub q3 (Slot.t s) q5)))) }
                                                        have q30 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q3 q29 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q22 23 rfl rfl)
                                                          (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) q23
                                                        have q31 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q3 q29 5 _ 23 rfl rfl) (Tropic.Mag.rootMark q3 q5)
                                                        have q32 := Tropic.Mag.ofUnit _ _ q5 _ q30
                                                        let q33 := Scale.v q10.u
                                                        have q34 := @Iff.mp _ (¬Tropic.Cmp q3 q33 q5 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q4)))
                                                        have q35 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q3 q29 6 q5 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q29 5 _ 23 rfl rfl) (Tropic.Step.cost_lb q3 q5)
                                                          (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q3 q5)
                                                        have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q3 q29 _ (@Tropic.Lin.radd q3 q29 q26 _ (@Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) q19 _
                                                          (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) q7 _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) (@Tropic.Op.subRow q3 q7 q19))) 2
                                                        have q38 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q3 q29 10 2 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) _ _ (Tropic.Op.castRow q3 2)
                                                        have q39 := Tropic.spot_intro q3 q29 12 (Scale.v ⊥) 23 rfl rfl
                                                        have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q29 13 q28 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 7 q24 23 rfl rfl) _ _ q39 (Tropic.Op.subRow q3 (Scale.v ⊥) q24)
                                                        have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q29 _ (@Tropic.Lin.radd q3 q29 _ _ (@Tropic.spot_intro q3 q29 11 _ 23 rfl rfl) _ _
                                                          (Tropic.spot_intro q3 q29 10 2 23 rfl rfl) _ _ (@Tropic.spot_intro q3 q29 12 _ 23 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ q40
                                                        have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38) _ q41
                                                        have q45 := fun (q43 : ¬Tropic.Good q3 true false q26) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q3 q19 q7) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q7 q19)
                                                          (@Tropic.Step.sign_cover q3 q26 q43))
                                                        have q46 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) (Classical.byContradiction q45)
                                                        have q47 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q46 2
                                                        have q48 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q42) _ q47
                                                        have q49 := Tropic.spot_intro q3 q29 11 (Tropic.Op.sub q3 (Scale.v ⊥) 2) 23 rfl rfl
                                                        have q50 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ _) Scale.v_bot)
                                                        have q52 := @Iff.mp _ (Tropic.Good q3 false false q28) (Tropic.Op.eqSub q3 (Scale.v ⊥) q24) rfl
                                                        have q53 := Tropic.Lin.ofGood q3 q29 true q19 true q28 (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q3 q29 13 q28 23 rfl rfl) (Tropic.Step.of_zero _ _ true q52)
                                                        have q57 := fun (q36 : ¬Tropic.Promo q3 true q19 q24) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q29 7 q24 23 rfl rfl) q36 :);
                                                          have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q53 :);
                                                          have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q49 q50) _ q54 :);
                                                          (Tropic.Lin.finish q3 q29 true q19 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                             (Nat.pow 23 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10)))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 23 12)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q55) 1
                                                             (@Tropic.checked q3 q29 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q3 q15 q19) (HB.ell_pos (Slot.I s))) :)
                                                        have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                                        have q59 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q3 q29 7 q24 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) (@And.left _ _
                                                          (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q9 _ _ q58 q21) (Tropic.Mag.twoMark q3 q5)
                                                        have q60 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q32 _ q31) _ (Tropic.Mag.plus _ _ _ _ q35 _ q59)
                                                        have q61 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 7 q24 23 rfl rfl) q58 q21 (Tropic.Mag.twoMark q3 q5)
                                                        have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q29 _ (@Tropic.Lin.radd q3 q29 q26 _ (Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) q19 _
                                                          (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) q7 _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) (@Tropic.Op.subRow q3 q7 q19))) _ (@Tropic.Lin.rzNeg q3 q29 _
                                                          (@Tropic.Lin.radd q3 q29 q25 _ (Tropic.spot_intro q3 q29 8 q25 23 rfl rfl) q7 _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) q6 _ (Tropic.spot_intro q3 q29 1 q6 23 rfl rfl)
                                                          (@Tropic.Op.subRow q3 q6 q7)))
                                                        have q65 := @Iff.mp _ (¬Tropic.Cmp q3 q33 q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q4)))
                                                        have q69 := fun (q64 : Tropic.Cmp q3 q9 q6 q19) => have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 1 q6 23 rfl rfl) _ _
                                                          (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) q64 (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q3 q5) :); have q67 := (Tropic.Mag.plus _ _ _ _ q59 _
                                                          (Tropic.Mag.plus _ _ _ _ q61 _ q66) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) _ _
                                                          (Tropic.spot_intro q3 q29 1 q6 23 rfl rfl) q8 q13 _ q67 (@Tropic.checked q3 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
                                                        have q70 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) q69
                                                        have q71 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q6 _ q63) (Tropic.Pack.spot (Nat.pow 23 3)) q70
                                                        have q74 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzNeg q3 q29 _ (@Tropic.Lin.radd q3 q29 q26 _ (Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) q19 _
                                                          (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) q7 _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) (@Tropic.Op.subRow q3 q7 q19)))
                                                        have q78 := fun (q76 : ¬Tropic.Good q3 true false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q3 true true q19) (Tropic.Op.ltNot q3 q15 q19) (HB.ell_pos (Slot.I s))
                                                          (Tropic.Step.sign_cover _ _ q76)
                                                        have q79 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) (Classical.byContradiction q78)
                                                        have q83 := fun (q81 : Tropic.Good q3 true true q26) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q3 q19 q7) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q7 q19) q81)
                                                        have q85 := fun (q73 : ¬Tropic.Cmp q3 q9 q26 q7) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) q73 :);
                                                          have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q75 (Tropic.Pack.spot (Nat.pow 23 3)) q79 :);
                                                          (Tropic.Lin.finish q3 q29 true q26 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q80) 0 (@Tropic.checked q3 q29 _ 23 rfl rfl) q83 :)
                                                        have q89 := fun (q86 : Tropic.Good q3 false false q26) => have q87 := (@Iff.mpr _ (Tropic.Good q3 true true q26) (Tropic.Op.leSub q3 q7 q19) (Tropic.Step.of_zero _ _ true q86) :);
                                                          (@Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q3 q19 q7) (Slot.ell_lt s) q87 :)
                                                        have q90 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) (Classical.byContradiction q85) q89
                                                          (Tropic.Mag.twoMark q3 q5)
                                                        have q93 := fun (q72 : Tropic.Cmp q3 q9 q6 q26) => have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 1 q6 23 rfl rfl) _ _
                                                          (Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) q72 (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q3 q5) :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                          (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 1 q6 23 rfl rfl) q8 q13 _ (Tropic.Mag.plus _ _ _ _ q90 _ q91) (@Tropic.checked q3 q29 _ 23 rfl rfl) :);
                                                          (Tropic.Mag.finish _ _ q92 :)
                                                        have q94 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) q93
                                                        have q98 := fun (q62 : ¬Tropic.Cmp q3 q9 q6 q25) => have q95 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q3 q29 8 q25 23 rfl rfl) q62 :);
                                                          have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q94 (Tropic.Pack.spot (Nat.pow 23 8)) q95 :);
                                                          (Tropic.Lin.finish q3 q29 false q6 false (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q3 q29 1 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))))
                                                             (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q96) 0
                                                             (@Tropic.checked q3 q29 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q65) :)
                                                        have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 8 q25 23 rfl rfl) (Classical.byContradiction q98)
                                                          (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.twoMark q3 q5)
                                                        have q101 := Tropic.spot_intro q3 q29 14 (x - Slot.mu s) 23 rfl rfl
                                                        have q102 := Tropic.Lin.radd _ _ _ _ q101 _ _ (Tropic.spot_intro q3 q29 4 q22 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 15 x 23 rfl rfl) (Tropic.Op.subRow q3 x q22)
                                                        have q103 := Tropic.Lin.rzPlus _ _ _ q102 _ (@Tropic.Lin.rzNeg q3 q29 _ (@Tropic.Lin.radd q3 q29 q26 _ (Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) q19 _
                                                          (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) q7 _ (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) (@Tropic.Op.subRow q3 q7 q19)))
                                                        have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q29 _ _ (@Tropic.spot_intro q3 q29 16 _ 23 rfl rfl) x _ (Tropic.spot_intro q3 q29 15 x 23 rfl rfl) q6 _
                                                          (Tropic.spot_intro q3 q29 1 q6 23 rfl rfl) (@Tropic.Op.subRow q3 q6 x)) _ (@Tropic.Lin.rzNeg q3 q29 _ (@Tropic.Lin.radd q3 q29 q25 _ (Tropic.spot_intro q3 q29 8 q25 23 rfl rfl) q7 _
                                                          (Tropic.spot_intro q3 q29 0 q7 23 rfl rfl) q6 _ (Tropic.spot_intro q3 q29 1 q6 23 rfl rfl) (@Tropic.Op.subRow q3 q6 q7)))
                                                        have q105 := Tropic.Lin.ofZero _ _ true q25 _ (Tropic.Lin.rzPlus _ _ _ q103 _ q104)
                                                        have q106 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q3 q29 3 q19 23 rfl rfl) (Classical.byContradiction q78)
                                                        have q110 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q3 q29 9 q26 23 rfl rfl) (Classical.byContradiction q45)
                                                        have q111 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q6 x)) (Tropic.Op.leSub q3 q6 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                        have q112 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q3 q29 16 _ 23 rfl rfl) q111
                                                        have q113 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q112
                                                        have q118 := fun (q116 : Tropic.Good q3 true true q25) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q3 q7 q6) (@And.left _ _ (@Params.gaps_floorWide q4)) (@Iff.mpr _ _
                                                          (@Tropic.Op.leSub q3 q6 q7) q116)
                                                        have q124 := fun (q121 : Tropic.Good q3 false false q25) => have q122 := (@Iff.mpr _ (Tropic.Good q3 true true q25) (Tropic.Op.leSub q3 q6 q7) (Tropic.Step.of_zero _ _ true q121) :);
                                                          (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q3 q7 q6) (And.left (Params.gaps_floorWide q4)) q122 :)
                                                        have q128 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
                                                        have q129 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.t s) q5)) (Tropic.Op.leSub q3 (Slot.t s) q5) q128
                                                        have q130 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q3 q29 17 _ 23 rfl rfl) q129
                                                        have q134 := fun (q126 : ¬Tropic.Promo q3 true (Slot.t s) q5) => have q127 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q29 6 q5 23 rfl rfl) q126 :);
                                                          have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q130 :);
                                                          have q132 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q29 _ _ _ (@Tropic.Lin.radd q3 q29 _ _ (@Tropic.spot_intro q3 q29 17 _ 23 rfl rfl) q5 _
                                                          (Tropic.spot_intro q3 q29 6 q5 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 2 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q3 _ q5))) _ q131 :);
                                                          (Tropic.Lin.finish q3 q29 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q3 q29 2 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))) q132 0 (@Tropic.checked q3 q29 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q3 q15
                                                          (Slot.t s)) (Slot.t_pos s)) :)
                                                        have q135 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q134)
                                                        have q136 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q3 q29 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 6 q5 23 rfl rfl) q135 q17 (Tropic.Mag.twoMark q3 q5)
                                                        have q139 := fun (q1 : ¬0 ≤ x - Slot.mu s) => have q109 := (Tropic.Lin.ofGood _ _ true q25 true _ _ q101 (Tropic.Step.sign_cover q3 (x - Slot.mu s) q1) :);
                                                          have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q109 _ q113 :); have q120 := (fun (q100 : ¬Tropic.Cmp q3 q9 q25 q22) =>
                                                          have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q29 4 q22 23 rfl rfl) q100 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q106
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q107 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q105 _ q108) _ q114 :);
                                                          (Tropic.Lin.finish q3 q29 true q25 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q3 q29 8 q25 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))) q115 0 (@Tropic.checked q3 q29 _ 23 rfl rfl) q118 :) :);
                                                          have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q29 8 q25 23 rfl rfl) _ _ (Tropic.spot_intro q3 q29 4 q22 23 rfl rfl) (Classical.byContradiction q120) q124
                                                          (Tropic.Mag.twoMark q3 q5) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q99) _ (Tropic.Mag.plus _ _ _ _ q125 _ q136) :);
                                                          have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q8 q13 _ (Tropic.Mag.plus _ _ _ _ q60 _ q137)
                                                          (@Tropic.checked q3 q29 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q138 :)
                                                        exact Classical.byContradiction q139))
  have c : z.Ticket s x k := ⟨a.live,a.wide,by unfold k; (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := z.toParams
                                                          let q3 := q2.toSettings
                                                          let q4 := q3.q
                                                          let q5 := Params.step q2 q4 (x - Slot.mu s)
                                                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                          let q9 : (Hy ℤ) := hnatCast q5
                                                          let q10 : (Hy ℝ) := hintCast q9
                                                          let q11 := HPrime.log q4
                                                          let q12 := q10 * q11
                                                          let q13 : (Hy ℝ) := hnatCast q3.n
                                                          let q14 := q12 / q13
                                                          let q15 := Tropic.Step.one q8
                                                          let q16 := Tropic.Op.inv q8 q13
                                                          have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q18 := HB.ell (Slot.I s)
                                                          let q19 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Params.fare q2 q4 q9 - (x - Slot.mu s)) fun h =>
                                                                                             q15) (Tropic.fork q8 2 (fun h => q10) fun h => q16)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10 / q13) fun h => q11) (Tropic.fork q8 6
                                                                                             (fun h => q12) fun h => q14))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => x - Slot.mu s) fun h => Slot.t s * Slot.ell s)
                                                            (Tropic.fork q8 10 (fun h => x) fun h => Tropic.Op.inv q8 2)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => 1 / 2) fun h => Tropic.Op.sub q8 (1 / 2) q11) (Tropic.fork q8 14
                                                            (fun h => Tropic.Op.sub q8 q15 q18) fun h => q18))) }
                                                          have q20 := Tropic.spot_intro q8 q19 8 (x - Slot.mu s) 23 rfl rfl
                                                          have q21 := Tropic.spot_intro q8 q19 9 (Slot.t s * Slot.ell s) 23 rfl rfl
                                                          have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ (Tropic.spot_intro q8 q19 10 x 23 rfl rfl) (Tropic.Op.subRow q8 x (Slot.t s * Slot.ell s))
                                                          have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q19 0 _ 23 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro q8 q19 7 q14 23 rfl rfl) (Tropic.Op.subRow q8 q14 (x - Slot.mu s))
                                                          have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
                                                          let q26 := Tropic.Step.two q8
                                                          have q27 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) (Scale.v q3.G) q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                          have q28 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) (Scale.v q3.G) q15 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q27)
                                                          let q30 := Scale.v (Params.d q2)
                                                          have q34 := Tropic.spot_intro q8 q19 11 (Tropic.Op.inv q8 2) 23 rfl rfl
                                                          have q35 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                          have q36 := Tropic.Lin.rscale _ _ _ _ q34 _ _ (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl) _ _ q35
                                                          have q37 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q8 q15 2) (Tropic.Op.oneRow q8)
                                                          have q38 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q19 12 (1 / 2) 23 rfl rfl) _ _ q34 _ _ q37
                                                          have q39 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzTimes _ _ _ q38 2)
                                                          have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 13 _ 23 rfl rfl) q11 _
                                                            (Tropic.spot_intro q8 q19 5 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q19 12 (1 / 2) 23 rfl rfl) (@Tropic.Op.subRow q8 _ q11)) 2) _ (@Tropic.Lin.rzNeg q8 q19 _
                                                            (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 14 _ 23 rfl rfl) q18 _ (Tropic.spot_intro q8 q19 15 q18 23 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl)
                                                            (@Tropic.Op.subRow q8 q15 q18)))
                                                          have q41 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q40)
                                                          have q44 := Tropic.spot_intro q8 q19 13 (Tropic.Op.sub q8 (1 / 2) q11) 23 rfl rfl
                                                          have q45 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (1 / 2) q11)) (Tropic.Op.leSub q8 (1 / 2) q11) (@And.left _ _ (@HPrime.log_bounds q4))
                                                          have q46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q44 q45) 2
                                                          have q49 := fun (q47 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q15 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q8 q18 q15) (Slot.ell_lt s) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q8 q15 q18) (@Tropic.Step.sign_cover q8 _ q47))
                                                          have q50 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q8 q19 14 _ 23 rfl rfl) (Classical.byContradiction q49)
                                                          have q51 := Tropic.Lin.plus _ _ _ _ _ q46 (Tropic.Pack.spot (Nat.pow 23 14)) q50
                                                          have q54 := fun (q33 : ¬Tropic.Promo q8 true q18 q11) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 5 q11 23 rfl rfl) q33 :);
                                                            have q43 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q42 2 :); have q52 := (Tropic.Lin.plus _ _ _ _ _
                                                            (Tropic.Lin.plus _ _ _ _ _ q41 _ q43) _ q51 :); (Tropic.Lin.finish q8 q19 true q18 true (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q8 q19 15 q18 23 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1))) (Tropic.Pack.times
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 11)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) 2) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap
                                                                                                               (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) 2))
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) 2) (Tropic.Pack.spot
                                                                                                               (Nat.pow 23 14)))) q52 0 (@Tropic.checked q8 q19 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 _ q18) (@HB.ell_pos _)) :)
                                                          have q55 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
                                                          let q57 := Tropic.Step.zero q8
                                                          have q59 := fun (q56 : Tropic.Good q8 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q8 true true q18) (Tropic.Op.ltNot q8 q57 q18) (HB.ell_pos (Slot.I s))
                                                            (Tropic.Step.of_zero q8 q18 true q56)
                                                          have q66 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.sharp) q13 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                          have q68 := fun (q65 : Tropic.Good q8 false false q16) => have q67 := (Iff.mp (Tropic.Step.inv_good q8 q13 q16 rfl false false) q65 :); (Tropic.Step.cmp_z _ _ _ _ q66 q67 :)
                                                          have q72 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                          have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q38 2) _ (@Tropic.Lin.rzTimes q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ q44 q11 _
                                                            (Tropic.spot_intro q8 q19 5 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q19 12 (1 / 2) 23 rfl rfl) (@Tropic.Op.subRow q8 _ q11)) 2)
                                                          have q77 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q76)
                                                          have q80 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) (@Tropic.Lin.ofGood q8 q19 _ q15 _ _ _ q44 q45) 2
                                                          have q83 := fun (q75 : ¬Tropic.Cmp q8 q26 q15 q11) => have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 5 q11 23 rfl rfl) q75 :);
                                                            have q79 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q78 2 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ q77 _
                                                            (Tropic.Lin.plus _ _ _ _ _ q79 _ q80) :); (Tropic.Lin.finish q8 q19 true q15 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 2) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                         (Tropic.Pack.spot (Nat.pow 23 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                         (Nat.pow 23 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 11)) 1))) 2) (Tropic.Pack.times
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 23 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) 2)
                                                                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) 2))) q81 0 (@Tropic.checked q8 q19 _ 23 rfl rfl)
                                                                                                         (Tropic.Step.pos_one q8) :)
                                                          have q84 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q11 23 rfl rfl) (Classical.byContradiction q83) q28
                                                            (Tropic.Mag.twoMark q8 q30)
                                                          have q92 := fun (q90 : ¬Tropic.Good q8 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) (Tropic.Op.ltNot q8 q57 (Slot.t s)) (Slot.t_pos s)
                                                            (Tropic.Step.sign_cover _ _ q90)
                                                          have q95 := fun (q93 : ¬Tropic.Good q8 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q8 true true q18) (Tropic.Op.ltNot q8 q57 q18) (HB.ell_pos (Slot.I s))
                                                            (Tropic.Step.sign_cover _ _ q93)
                                                          have q96 := Tropic.Step.prod_sign q8 (Slot.t s) q18 (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q92) (Classical.byContradiction q95)
                                                          have q101 := fun (q99 : ¬Tropic.Good q8 true false q11) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q54) (Tropic.Step.sign_cover _ _ q99)
                                                          have q102 := Tropic.Step.prod_sign q8 q10 q11 q12 rfl false false (@And.left _ _ (@Params.fare_step_trigger q2 q4 _)) (Classical.byContradiction q101)
                                                          have q105 := fun (q103 : ¬Tropic.Good q8 true false q16) => @Iff.mp (q13 > 0) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q57 q13) (@And.left _ _ (@Settings.on_n q3))
                                                            (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q13 q16 rfl _ _) (@Tropic.Step.sign_cover q8 q16 q103))
                                                          have q106 := Tropic.Step.prod_sign q8 q12 q16 q14 (Tropic.Op.divRow q8 q12 q13) false false q102 (Classical.byContradiction q105)
                                                          have q117 := Tropic.spot_intro q8 q19 0 (Params.fare q2 q4 q9 - (x - Slot.mu s)) 23 rfl rfl
                                                          have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q11 23 rfl rfl) (Classical.byContradiction q83) q28
                                                            (Tropic.Mag.twoMark q8 (Scale.v q3.G))
                                                          have q121 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.G) q15 (Params.fare q2 q4 q9 - (x - Slot.mu s))) (@Iff.refl _) hk
                                                          have q122 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))))) 23 rfl rfl
                                                          have q124 := fun (q1 : ¬Params.Seat q2 q5) => have q32 := (fun (q29 : Tropic.Good q8 false false q10) => Tropic.Step.cmp_z q8 q30 (q10 / q13) q15 q1
                                                            (@Tropic.Step.prod_left q8 q10 q16 _ (@Tropic.Op.divRow q8 q10 q13) q29) :); have q60 := (Tropic.Step.prod_nz q8 q10 q11 q12 rfl q32 (Tropic.Step.cmp_link _ q26 _ _ q55 q59) :);
                                                            have q61 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q19 2 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q11 23 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q19 6 q12 23 rfl rfl) rfl q60 :); have q62 := (Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q61) :); have q63 := (Tropic.Mag.plus _ _ _ _
                                                            (@Tropic.Mag.ofUnit q8 q19 _ _ (@Tropic.Mag.ofMul q8 q19 q10 _ (@Tropic.spot_intro q8 q19 2 q10 23 rfl rfl) q16 _ (@Tropic.spot_intro q8 q19 3 q16 23 rfl rfl) _ _
                                                            (@Tropic.spot_intro q8 q19 4 _ 23 rfl rfl) (@Tropic.Op.divRow q8 q10 q13) (@Tropic.Step.cmp_z q8 _ _ q15 q1))) _ q62 :); have q64 := (Tropic.Mag.plus _ _ _ _
                                                            (@Tropic.Mag.ofUnit q8 q19 _ _ (@Tropic.Mag.ofOne q8 q19 _ (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl))) _ q63 :); have q69 := (Tropic.Step.prod_nz _ q12 _ q14
                                                            (Tropic.Op.divRow q8 q12 q13) q60 q68 :); have q70 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q19 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q8 q19 3 q16 23 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q19 7 q14 23 rfl rfl) (Tropic.Op.divRow q8 q12 q13) q69 :); have q71 := (Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q70) :); have q87 := (fun
                                                            (q25 : Tropic.Cmp q8 q26 q14 x) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 10 x 23 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl) q72
                                                            (Tropic.Step.cmp_link _ _ _ _ q25 q69) (Tropic.Mag.rootMark q8 q30) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 7 q14 23 rfl rfl) _ _
                                                            (Tropic.spot_intro q8 q19 10 x 23 rfl rfl) q25 q69 (Tropic.Mag.twoMark q8 q30) :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q71 _ q73) _
                                                            (Tropic.Mag.plus _ _ _ _ q74 _ q84) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl) _ _
                                                            (@Tropic.spot_intro q8 q19 4 _ 23 rfl rfl) q1 q28 _ (Tropic.Mag.plus _ _ _ _ q64 _ q85) (@Tropic.checked q8 q19 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :) :);
                                                            have q88 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 10 x 23 rfl rfl) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q24)
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q88 :); have q108 := (fun (q98 : Tropic.Good q8 true true q14) => Tropic.Step.prod_nz _ q12 _ _
                                                            (Tropic.Op.divRow q8 q12 q13) q60 q68 (Tropic.Step.sign_zero _ _ q106 q98) :); have q110 := (fun (q6 : ¬Tropic.Promo q8 true q14 (Params.fare q2 q4 q9 - (x - Slot.mu s))) =>
                                                            have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Lin.ofGood _ _ _ q14 false _ _ q21 q96) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
                                                            (@Tropic.Lin.ofNotPromo q8 q19 q14 _ _ _ (@Tropic.spot_intro q8 q19 0 _ 23 rfl rfl) q6) :); (Tropic.Lin.finish q8 q19 true q14 true (Tropic.Pack.spot (Nat.pow 23 7))
                                                            (@Tropic.spot_intro q8 _ 7 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                            (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q97) 0 (@Tropic.checked q8 q19 _ 23 rfl rfl) q108 :) :);
                                                            have q111 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110) :); have q112 := (Tropic.Mag.ofUnit _ _ (Scale.v q3.G) _ (@Tropic.Mag.ofMul q8 q19 q10 _
                                                            (Tropic.spot_intro q8 q19 2 q10 23 rfl rfl) q16 _ (Tropic.spot_intro q8 q19 3 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 4 _ 23 rfl rfl) (@Tropic.Op.divRow q8 q10 q13)
                                                            (@Tropic.Step.cmp_z q8 q30 _ q15 q1)) :); have q113 := (Tropic.Mag.strong _ _ (Scale.v q3.G) _ _ _ (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl) _ _
                                                            (@Tropic.spot_intro q8 q19 4 _ 23 rfl rfl) q1 q28 :); have q114 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q19 _ _ (@Tropic.Mag.ofOne q8 q19 _
                                                            (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q112 _ q113) :); have q115 := (Tropic.Mag.ofUnit _ _ (Scale.v q3.G) _ (Tropic.Mag.negUnit _ _ _ q61) :);
                                                            have q116 := (Tropic.Mag.ofUnit _ _ (Scale.v q3.G) _ (Tropic.Mag.negUnit _ _ _ q70) :); have q118 := (Tropic.Mag.weak _ _ _ q26 _ _
                                                            (Tropic.spot_intro q8 q19 7 q14 23 rfl rfl) _ _ q117 q111 q69 (Tropic.Mag.twoMark q8 (Scale.v q3.G)) :); have q120 := (Tropic.Mag.plus _ _ _ _
                                                            (Tropic.Mag.plus _ _ _ _ q115 _ q116) _ (Tropic.Mag.plus _ _ _ _ q118 _ q119) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ q117 _ _
                                                            (Tropic.spot_intro q8 q19 1 q15 23 rfl rfl) q121 (Tropic.Step.cmp_link _ q26 _ _ q111 q69) _ (Tropic.Mag.plus _ _ _ _ q114 _ q120) q122 :); (Tropic.Mag.finish _ _ q123 :)
                                                          exact Classical.byContradiction q124)⟩
  have ar := c.arrow_ev a.live.mu (by unfold k; (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := z.toParams
                                                 let q3 := q2.toSettings
                                                 let q4 := Scale.v q3.sharp
                                                 let q5 := q3.q
                                                 let q6 := x - Slot.mu s
                                                 let q7 : (Hy ℤ) := hnatCast (Params.step q2 q5 q6)
                                                 let q8 := Params.fare q2 q5 q7
                                                 let q9 := Slot.mu s + q8
                                                 let q10 := q9 - x
                                                 let q11 := max q10 0
                                                 have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q13 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q12 }
                                                 let q14 := Tropic.Step.zero q13
                                                 let q15 := Tropic.Op.sub q13 q11 q14
                                                 let q16 := HPrime.log q5
                                                 let q17 : (Hy ℝ) := hnatCast q3.n
                                                 let q18 := hintCast q7 * q16 / q17
                                                 let q19 := Tropic.Op.sub q13 q11 q10
                                                 let q20 := max q6 0
                                                 let q21 := q16 / q17
                                                 let q22 := q20 + q21
                                                 let q23 := Tropic.Step.one q13
                                                 let q24 := HB.ell (Slot.I s)
                                                 let q25 := Tropic.Op.sub q13 q23 q24
                                                 let q26 := Params.floorWide q2
                                                 let q27 := Tropic.Op.sub q13 q26 q23
                                                 let q28 := Params.slotCap q2
                                                 have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 let q30 := q3.bar
                                                 let q31 := Scale.v q3.h
                                                 let q32 : (Tropic.Basis q13) := { base := 31, env := Tropic.fork q13 19 (Tropic.fork q13 9 (Tropic.fork q13 4 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => q14)
                                                                                     (Tropic.fork q13 2 (fun h => q11) (Tropic.fork q13 3 (fun h => Slot.t s * Slot.ell s) fun h => q18))) (Tropic.fork q13 6 (Tropic.fork q13 5 (fun h => q9)
                                                                                     fun h => q10) (Tropic.fork q13 7 (fun h => x) (Tropic.fork q13 8 (fun h => q19) fun h => q6)))) (Tropic.fork q13 14 (Tropic.fork q13 11 (Tropic.fork q13 10
                                                                                     (fun h => Tropic.Op.sub q13 q20 q6) fun h => q20) (Tropic.fork q13 12 (fun h => q21) (Tropic.fork q13 13 (fun h => q22) fun h =>
                                                                                     Tropic.Op.sub q13 q18 q22))) (Tropic.fork q13 16 (Tropic.fork q13 15 (fun h => Tropic.Op.sub q13 q6 q18) fun h => q25) (Tropic.fork q13 17 (fun h => q24)
                                                                                     (Tropic.fork q13 18 (fun h => q23) fun h => Tropic.Op.sub q13 q20 q14))))) (Tropic.fork q13 29 (Tropic.fork q13 24 (Tropic.fork q13 21 (Tropic.fork q13 20
                                                   (fun h => Tropic.Op.sub q13 q26 x) fun h => q26) (Tropic.fork q13 22 (fun h => q27) (Tropic.fork q13 23 (fun h => Tropic.Op.sub q13 (Slot.t s) q28) fun h => q28))) (Tropic.fork q13 26
                                                   (Tropic.fork q13 25 (fun h => Slot.t s) fun h => q16) (Tropic.fork q13 27 (fun h => Tropic.Step.cost q13 q28) (Tropic.fork q13 28 (fun h => Tropic.Op.inv q13 2) fun h => 1 / 2))))
                                                   (Tropic.fork q13 34 (Tropic.fork q13 31 (Tropic.fork q13 30 (fun h => Tropic.Op.sub q13 (1 / 2) q16) fun h => hnatCast q3.T ^ 4) (Tropic.fork q13 32 (fun h => q17) (Tropic.fork q13 33
                                                   (fun h => Tropic.Op.inv q13 q17) fun h => hnatCast q3.T))) (Tropic.fork q13 37 (Tropic.fork q13 35 (fun h => q30) (Tropic.fork q13 36 (fun h => q31) fun h => Tropic.Step.cost q13 q31))
                                                   (Tropic.fork q13 38 (fun h => Scale.v q3.G) (Tropic.fork q13 39 (fun h => Tropic.Step.cost q13 (Scale.v q3.G)) fun h => q8 - q6))))) }
                                                 have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q32 0 q15 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 1 q14 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 2 q11 31 rfl rfl)
                                                   (Tropic.Op.subRow q13 q11 q14)
                                                 have q34 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzNeg _ _ _ q33)
                                                 have q35 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q13 q32 1 q14 31 rfl rfl) rfl
                                                 let q37 := Tropic.Step.two q13
                                                 let q40 := Scale.v q3.u
                                                 have q41 := @Iff.mp _ (¬Tropic.Cmp q13 q40 q30 q23) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                 let q42 := Scale.v q3.r
                                                 have q43 := Tropic.Step.cmp_link q13 q42 q30 q23 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q41)
                                                 have q46 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                                 have q47 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q13 q32 1 q14 31 rfl rfl) q46
                                                 have q50 := Tropic.spot_intro q13 q32 3 (Slot.t s * Slot.ell s) 31 rfl rfl
                                                 have q51 := Tropic.Lin.radd _ _ _ _ q50 _ _ (Tropic.spot_intro q13 q32 4 q18 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 5 q9 31 rfl rfl) rfl
                                                 have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q32 8 q19 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 6 q10 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 2 q11 31 rfl rfl)
                                                   (Tropic.Op.subRow q13 q11 q10)
                                                 have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q32 _ (@Tropic.Lin.radd q13 q32 q10 _ (@Tropic.spot_intro q13 q32 6 q10 31 rfl rfl) x _
                                                   (@Tropic.spot_intro q13 q32 7 x 31 rfl rfl) q9 _ (Tropic.spot_intro q13 q32 5 q9 31 rfl rfl) (@Tropic.Op.subRow q13 q9 x))) _ q52
                                                 have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q32 _ (@Tropic.Lin.radd q13 q32 q6 _ (@Tropic.spot_intro q13 q32 9 q6 31 rfl rfl) _ _ q50 x _
                                                   (@Tropic.spot_intro q13 q32 7 x 31 rfl rfl) (@Tropic.Op.subRow q13 x _))) _ (@Tropic.Lin.radd q13 q32 _ _ (@Tropic.spot_intro q13 q32 10 _ 31 rfl rfl) q6 _
                                                   (@Tropic.spot_intro q13 q32 9 q6 31 rfl rfl) q20 _ (@Tropic.spot_intro q13 q32 11 q20 31 rfl rfl) (@Tropic.Op.subRow q13 q20 q6))
                                                 have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzPlus q13 q32 _ (@Tropic.Lin.radd q13 q32 q20 _ (@Tropic.spot_intro q13 q32 11 q20 31 rfl rfl) q21 _
                                                   (@Tropic.spot_intro q13 q32 12 q21 31 rfl rfl) q22 _ (@Tropic.spot_intro q13 q32 13 q22 31 rfl rfl) rfl) _ (@Tropic.Lin.radd q13 q32 _ _ (@Tropic.spot_intro q13 q32 14 _ 31 rfl rfl) q22 _
                                                   (@Tropic.spot_intro q13 q32 13 q22 31 rfl rfl) q18 _ (Tropic.spot_intro q13 q32 4 q18 31 rfl rfl) (@Tropic.Op.subRow q13 q18 q22)))
                                                 have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q51 _ q53) _ q55
                                                 have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q32 _ q51) _ (@Tropic.Lin.rzPlus q13 q32 _ (@Tropic.Lin.radd q13 q32 q10 _ (Tropic.spot_intro q13 q32 6 q10 31 rfl rfl) x _
                                                   (@Tropic.spot_intro q13 q32 7 x 31 rfl rfl) q9 _ (Tropic.spot_intro q13 q32 5 q9 31 rfl rfl) (@Tropic.Op.subRow q13 q9 x)) _ (@Tropic.Lin.rzNeg q13 q32 _ q52))
                                                 have q59 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzPlus q13 q32 _ (@Tropic.Lin.radd q13 q32 q6 _ (@Tropic.spot_intro q13 q32 9 q6 31 rfl rfl) _ _ q50 x _
                                                   (@Tropic.spot_intro q13 q32 7 x 31 rfl rfl) (@Tropic.Op.subRow q13 x _)) _ (@Tropic.Lin.radd q13 q32 _ _ (@Tropic.spot_intro q13 q32 15 _ 31 rfl rfl) q18 _
                                                   (Tropic.spot_intro q13 q32 4 q18 31 rfl rfl) q6 _ (@Tropic.spot_intro q13 q32 9 q6 31 rfl rfl) (@Tropic.Op.subRow q13 q6 q18)))
                                                 have q60 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q58 _ q59)
                                                 have q61 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q14)
                                                 have q62 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q13 q32 1 q14 31 rfl rfl) q61
                                                 have q63 := Tropic.Lin.plus _ _ _ _ _ q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) q62
                                                 have q66 := @Iff.mp (q6 ≤ q8) (Tropic.Good q13 true true (Tropic.Op.sub q13 q6 q18)) (Tropic.Op.leSub q13 q6 q18) (@And.left _ _ (@And.right _ _ (@Params.fare_step_trigger q2 q5 q6)))
                                                 have q67 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q13 q32 15 _ 31 rfl rfl) q66
                                                 have q73 := fun (q57 : ¬Tropic.Good q13 false false q19) => have q64 := (Tropic.Step.of_zero _ q15 true (Tropic.Op.maxComp q13 q10 q14 q57) :); have q65 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _
                                                   (Tropic.spot_intro q13 q32 0 q15 31 rfl rfl) q64 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q65 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 15))) q67 :); have q71 := (fun (q69 : Tropic.Good q13 true true q19) => have q70 := (Tropic.Step.sign_zero _ q19 (Tropic.Op.maxX q13 q10 q14) q69 :); (q57 q70 :) :);
                                                   (Tropic.Lin.finish q13 q32 true q19 true (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro q13 q32 8 q19 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 31 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))))))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))
                                                      (Tropic.Lin.plus _ _ _ _ _ q63 _ q68) 0 (@Tropic.checked q13 q32 _ 31 rfl rfl) q71 :)
                                                 have q74 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q73)
                                                 have q75 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q13 q32 8 q19 31 rfl rfl) q74
                                                 have q76 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q75
                                                 have q79 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q32 9 q6 31 rfl rfl) _ _ q50 _ _ (Tropic.spot_intro q13 q32 7 x 31 rfl rfl) (Tropic.Op.subRow q13 x (Slot.t s * Slot.ell s))
                                                 have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q32 _ (@Tropic.Lin.radd q13 q32 q25 _ (@Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) q24 _
                                                   (@Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) q23 _ (@Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (@Tropic.Op.subRow q13 q23 q24))) _ (@Tropic.Lin.rzNeg q13 q32 _
                                                   (@Tropic.Lin.radd q13 q32 _ _ (@Tropic.spot_intro q13 q32 10 _ 31 rfl rfl) q6 _ (Tropic.spot_intro q13 q32 9 q6 31 rfl rfl) q20 _ (@Tropic.spot_intro q13 q32 11 q20 31 rfl rfl)
                                                   (@Tropic.Op.subRow q13 q20 q6)))
                                                 have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q32 _ _ (@Tropic.spot_intro q13 q32 20 _ 31 rfl rfl) x _ (Tropic.spot_intro q13 q32 7 x 31 rfl rfl) q26 _
                                                   (@Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) (@Tropic.Op.subRow q13 q26 x)) _ (@Tropic.Lin.rzNeg q13 q32 _ (@Tropic.Lin.radd q13 q32 q27 _
                                                   (Tropic.spot_intro q13 q32 22 q27 31 rfl rfl) q23 _ (@Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) q26 _ (@Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) (@Tropic.Op.subRow q13 q26 q23)))
                                                 have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q32 _ _ (@Tropic.spot_intro q13 q32 19 _ 31 rfl rfl) q14 _ (Tropic.spot_intro q13 q32 1 q14 31 rfl rfl) q20 _
                                                   (@Tropic.spot_intro q13 q32 11 q20 31 rfl rfl) (@Tropic.Op.subRow q13 q20 q14)) _ q81
                                                 have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q79 _ q80) _ q82
                                                 have q84 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q13 q32 1 q14 31 rfl rfl) q61
                                                 have q85 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) q84
                                                 have q88 := fun (q86 : ¬Tropic.Good q13 true false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q13 true true q24) (Tropic.Op.ltNot q13 q14 q24) (HB.ell_pos (Slot.I s))
                                                   (Tropic.Step.sign_cover _ _ q86)
                                                 have q89 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) (Classical.byContradiction q88)
                                                 have q91 := @Iff.mp _ (¬Tropic.Cmp q13 q28 q26 q23) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                 have q92 := Tropic.spot_intro q13 q32 25 (Slot.t s) 31 rfl rfl
                                                 have q95 := fun (q93 : Tropic.Good q13 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q13 true true (Slot.t s)) (Tropic.Op.ltNot q13 q14 (Slot.t s)) (Slot.t_pos s)
                                                   (Tropic.Step.of_zero q13 (Slot.t s) true q93)
                                                 have q98 := fun (q96 : Tropic.Good q13 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q13 true true q24) (Tropic.Op.ltNot q13 q14 q24) (HB.ell_pos (Slot.I s))
                                                   (Tropic.Step.of_zero q13 q24 true q96)
                                                 have q99 := Tropic.Step.prod_nz q13 (Slot.t s) q24 (Slot.t s * Slot.ell s) rfl q95 q98
                                                 have q100 := Tropic.Mag.ofMul _ _ _ _ q92 _ _ (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) _ _ q50 rfl q99
                                                 have q101 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q13 q28 q40) _ q100
                                                 have q103 := Tropic.spot_intro q13 q32 28 (Tropic.Op.inv q13 2) 31 rfl rfl
                                                 have q104 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 2)
                                                 have q105 := Tropic.Lin.rscale _ _ _ _ q103 _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ q104
                                                 have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q32 _ (@Tropic.Lin.radd q13 q32 q25 _ (@Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) q24 _
                                                   (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) q23 _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (@Tropic.Op.subRow q13 q23 q24))) _ q105
                                                 have q107 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q13 q23 2) (Tropic.Op.oneRow q13)
                                                 have q108 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q13 q32 29 (1 / 2) 31 rfl rfl) _ _ q103 _ _ q107
                                                 have q109 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q108 2) _ (@Tropic.Lin.rzTimes q13 q32 _ (@Tropic.Lin.radd q13 q32 _ _ (@Tropic.spot_intro q13 q32 30 _ 31 rfl rfl) q16 _
                                                   (Tropic.spot_intro q13 q32 26 q16 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 29 (1 / 2) 31 rfl rfl) (@Tropic.Op.subRow q13 _ q16)) 2)
                                                 have q110 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q106 _ q109)
                                                 have q115 := fun (q113 : ¬Tropic.Good q13 true false q25) => @Iff.mp (q24 < 1) _ (Tropic.Op.ltNot q13 q24 q23) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q23 q24)
                                                   (@Tropic.Step.sign_cover q13 q25 q113))
                                                 have q116 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) (Classical.byContradiction q115)
                                                 have q117 := Tropic.spot_intro q13 q32 30 (Tropic.Op.sub q13 (1 / 2) q16) 31 rfl rfl
                                                 have q118 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (1 / 2) q16)) (Tropic.Op.leSub q13 (1 / 2) q16) (@And.left _ _ (@HPrime.log_bounds q5))
                                                 have q119 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q117 q118) 2
                                                 have q120 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 16)) q116 _ q119
                                                 have q123 := fun (q102 : ¬Tropic.Promo q13 true q24 q16) => have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q32 26 q16 31 rfl rfl) q102 :);
                                                   have q112 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) q111 2 :); have q121 := (Tropic.Lin.plus _ _ _ _ _
                                                   (Tropic.Lin.plus _ _ _ _ _ q110 _ q112) _ q120 :); (Tropic.Lin.finish q13 q32 true q24 true (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl)
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))))
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 28)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                         (Nat.pow 31 18)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 29)) 1)
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 28)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) 2)))
                                                                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16))
                                                                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))) 2))) q121 0 (@Tropic.checked q13 q32 _ 31 rfl rfl)
                                                                                                         (@Iff.mp _ _ (Tropic.Op.ltNot q13 q14 q24) (HB.ell_pos (Slot.I s))) :)
                                                 have q124 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123)
                                                 have q125 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 26 q16 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (Settings.q_log q3)
                                                   (Tropic.Step.cmp_link _ q37 _ _ q124 q98) (@Tropic.Mag.rightMark q13 _ q28 q40 (@Tropic.Mag.rootMark q13 _))
                                                 have q126 := @Iff.mp _ (¬Tropic.Cmp q13 q40 q28 q23) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                 have q127 := Tropic.spot_intro q13 q32 27 (Tropic.Step.cost q13 q28) 31 rfl rfl
                                                 have q128 := Tropic.Mag.twoMark q13 (Tropic.Mag.join q13 q28 q40)
                                                 have q129 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q13 q32 24 q28 31 rfl rfl) _ _ q127 (Tropic.Step.cost_lb q13 q28) (Tropic.Step.cmp_z _ _ _ _ q126) q128
                                                 have q130 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q32 _ q28 _ (@Tropic.spot_intro q13 q32 27 _ 31 rfl rfl) (@Tropic.Mag.leftMark q13 _ q28 q40 (@Tropic.Mag.rootMark q13 _))) _ q129
                                                 have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q125) _ q130
                                                 have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q32 _ (@Tropic.Lin.radd q13 q32 q25 _ (Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) q24 _
                                                   (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) q23 _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (@Tropic.Op.subRow q13 q23 q24))) _ (@Tropic.Lin.rzNeg q13 q32 _
                                                   (@Tropic.Lin.radd q13 q32 q27 _ (Tropic.spot_intro q13 q32 22 q27 31 rfl rfl) q23 _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) q26 _ (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl)
                                                   (@Tropic.Op.subRow q13 q26 q23)))
                                                 have q135 := @Iff.mp _ (¬Tropic.Cmp q13 q40 q26 q23) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                 have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 24 q28 31 rfl rfl) q126 q43 _ (@Tropic.Mag.plus q13 q32 _ _
                                                   (@Tropic.Mag.ofUnit q13 q32 _ _ (@Tropic.Mag.ofOne q13 q32 _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl))) _ q130) (@Tropic.checked q13 q32 _ 31 rfl rfl)
                                                 have q141 := fun (q134 : Tropic.Cmp q13 q37 q26 q24) => have q136 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) q134 (Tropic.Step.cmp_z _ _ _ _ q135) q128 :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 q32 _ q37 q24 _
                                                   (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) q16 _ (Tropic.spot_intro q13 q32 26 q16 31 rfl rfl) q124 q98 q128) _ q136 :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) q91 q43 _ (Tropic.Mag.plus _ _ _ _ q125 _ q137) (@Tropic.checked q13 q32 _ 31 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q139) :)
                                                 have q142 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) q141
                                                 have q143 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q26 _ q133) (Tropic.Pack.spot (Nat.pow 31 17)) q142
                                                 have q146 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzNeg q13 q32 _ (@Tropic.Lin.radd q13 q32 q25 _ (Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) q24 _
                                                   (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) q23 _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (@Tropic.Op.subRow q13 q23 q24)))
                                                 have q148 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) (Classical.byContradiction q88)
                                                 have q152 := fun (q150 : Tropic.Good q13 true true q25) => @Iff.mp (q24 < 1) _ (Tropic.Op.ltNot q13 q24 q23) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 q23 q24) q150)
                                                 have q154 := fun (q145 : ¬Tropic.Cmp q13 q37 q25 q23) => have q147 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) q145 :);
                                                   have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))) q147 (Tropic.Pack.spot (Nat.pow 31 17)) q148 :);
                                                   (Tropic.Lin.finish q13 q32 true q25 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Lin.plus _ _ _ _ _ q146 _ q149) 0 (@Tropic.checked q13 q32 _ 31 rfl rfl) q152 :)
                                                 have q158 := fun (q155 : Tropic.Good q13 false false q25) => have q156 := (@Iff.mpr _ (Tropic.Good q13 true true q25) (Tropic.Op.leSub q13 q23 q24) (Tropic.Step.of_zero _ _ true q155) :);
                                                   (@Iff.mp (q24 < 1) _ (Tropic.Op.ltNot q13 q24 q23) (Slot.ell_lt s) q156 :)
                                                 have q159 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (Classical.byContradiction q154) q158
                                                   (Tropic.Mag.twoMark q13 q28)
                                                 have q162 := fun (q144 : Tropic.Cmp q13 q37 q26 q25) => have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) q144 (Tropic.Step.cmp_z _ _ _ _ q135) (Tropic.Mag.twoMark q13 q28) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) q91 q43 _ (Tropic.Mag.plus _ _ _ _ q159 _ q160) (@Tropic.checked q13 q32 _ 31 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ q161 :)
                                                 have q163 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) q162
                                                 have q167 := fun (q132 : ¬Tropic.Cmp q13 q37 q26 q27) => have q164 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q32 22 q27 31 rfl rfl) q132 :);
                                                   have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 16)) q163 (Tropic.Pack.spot (Nat.pow 31 22)) q164 :);
                                                   (Tropic.Lin.finish q13 q32 false q26 false (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))))
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))))))
                                                      (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 22)))) (Tropic.Lin.plus _ _ _ _ _ q143 _ q165) 0
                                                      (@Tropic.checked q13 q32 _ 31 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q135) :)
                                                 have q168 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 22 q27 31 rfl rfl) (Classical.byContradiction q167)
                                                   (Tropic.Step.cmp_z _ _ _ _ q135) q128
                                                 have q169 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 q32 _ q37 q24 _ (Tropic.spot_intro q13 q32 17 q24 31 rfl rfl) q16 _
                                                   (Tropic.spot_intro q13 q32 26 q16 31 rfl rfl) q124 q98 q128) _ q168
                                                 have q173 := fun (q170 : Tropic.Good q13 false false q27) => have q171 := (@Iff.mpr _ (Tropic.Good q13 true true q27) (Tropic.Op.leSub q13 q26 q23) (Tropic.Step.of_zero _ _ true q170) :);
                                                   (@Iff.mp (1 < q26) _ (Tropic.Op.ltNot q13 q23 q26) (And.left (Params.gaps_floorWide q2)) q171 :)
                                                 have q177 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x k) c))
                                                 have q178 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 (Slot.t s) q28)) (Tropic.Op.leSub q13 (Slot.t s) q28) q177
                                                 have q179 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q13 q32 23 _ 31 rfl rfl) q178
                                                 have q183 := fun (q175 : ¬Tropic.Promo q13 true (Slot.t s) q28) => have q176 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q32 24 q28 31 rfl rfl) q175 :);
                                                   have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) q176 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))) q179 :);
                                                   have q181 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q32 _ _ _ (@Tropic.Lin.radd q13 q32 _ _ (@Tropic.spot_intro q13 q32 23 _ 31 rfl rfl) q28 _
                                                   (Tropic.spot_intro q13 q32 24 q28 31 rfl rfl) _ _ q92 (@Tropic.Op.subRow q13 _ q28))) _ q180 :);
                                                   (Tropic.Lin.finish q13 q32 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 31 25)) q92 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 23))
                                                      (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 31 23))))) q181 0 (@Tropic.checked q13 q32 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q14 (Slot.t s)) (Slot.t_pos s)) :)
                                                 have q184 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q183)
                                                 have q185 := Tropic.Mag.weak _ _ _ q37 _ _ q92 _ _ (Tropic.spot_intro q13 q32 24 q28 31 rfl rfl) q184 q95 q128
                                                 have q189 := fun (q90 : Tropic.Cmp q13 q37 q27 (Slot.t s * Slot.ell s)) => have q174 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 22 q27 31 rfl rfl) _ _ q50 q90 q173 q128 :);
                                                   have q186 := (Tropic.Mag.plus _ _ _ _ q169 _ (Tropic.Mag.plus _ _ _ _ q174 _ q185) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) q91 q43 _ (Tropic.Mag.plus _ _ _ _ q131 _ q186) (@Tropic.checked q13 q32 _ 31 rfl rfl) :);
                                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q187 q139) :)
                                                 have q190 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 17)) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q50 q189)
                                                 have q191 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q13 q32 16 q25 31 rfl rfl) (Classical.byContradiction q115)
                                                 have q192 := Tropic.Lin.ofGood _ _ true q27 false _ _ (@Tropic.spot_intro q13 q32 10 _ 31 rfl rfl) (Tropic.Op.maxX q13 q6 q14)
                                                 have q193 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 16)) q191 (Tropic.Pack.spot (Nat.pow 31 10)) q192
                                                 have q194 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q26 x)) (Tropic.Op.leSub q13 q26 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x k) c))
                                                 have q195 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q13 q32 20 _ 31 rfl rfl) q194
                                                 have q201 := fun (q199 : Tropic.Good q13 true true q27) => @Iff.mp (1 < q26) _ (Tropic.Op.ltNot q13 q23 q26) (And.left (Params.gaps_floorWide q2)) (@Iff.mpr _ _
                                                   (Tropic.Op.leSub q13 q26 q23) q199)
                                                 have q203 := fun (q78 : ¬Tropic.Cmp q13 q37 q27 (Tropic.Op.sub q13 q20 q14)) => have q196 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q13 q32 19 _ 31 rfl rfl) q78 :);
                                                   have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) q196 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) q195 :);
                                                   have q198 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q85 _ q190) _ (Tropic.Lin.plus _ _ _ _ _ q193 _ q197) :);
                                                   (Tropic.Lin.finish q13 q32 true q27 true (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.spot_intro q13 q32 22 q27 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 31 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 31 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 31 21)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20)))))) q198 0 (@Tropic.checked q13 q32 _ 31 rfl rfl) q201 :)
                                                 have q205 := fun (q77 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 q20 q6)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q203) q173 (Tropic.Op.maxComp q13 q6 q14 q77)
                                                 have q206 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q205)
                                                 have q207 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q13 q32 10 _ 31 rfl rfl) q206
                                                 have q210 := @Iff.mp _ (¬Tropic.Cmp q13 q4 (hnatCast q3.T) q23) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                 have q212 := fun (q209 : Tropic.Good q13 false false (hnatCast q3.T ^ 4)) => have q211 := (@Iff.mp (Tropic.Good q13 false false (hnatCast q3.T ^ 4)) (Tropic.Good q13 false false
                                                   (hnatCast q3.T)) (@Tropic.Step.pow_zero_link q13 _ _ 3 rfl) q209 :); (Tropic.Step.cmp_z _ _ _ _ q210 q211 :)
                                                 have q213 := @Iff.mp _ (¬Tropic.Cmp q13 q4 q17 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                 have q214 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q13 q32 32 q17 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q32 33 _ 31 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q213)
                                                 let q215 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q4 q40) q28) (Scale.v (Params.d q2))) q42) q31)
                                                   (Scale.v q3.G)
                                                 have q216 := Tropic.Mag.ofUnit _ _ q215 _ (Tropic.Mag.negUnit _ _ _ q214)
                                                 have q217 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q32 _ _ (@Tropic.Mag.ofUnit q13 q32 _ _ (@Tropic.Mag.ofOne q13 q32 _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl))) 4) _ q216
                                                 have q218 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q215 _ q31 (@Tropic.Mag.leftMark q13 q215 _ _ (@Tropic.Mag.rootMark q13 q215)))
                                                 have q219 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q218)
                                                 have q223 := fun (q221 : Tropic.Good q13 false false (Tropic.Op.inv q13 q17)) => Tropic.Step.cmp_z _ _ _ _ q213 (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q17 _ rfl _ _) q221)
                                                 have q224 := Tropic.Step.prod_nz q13 q16 (Tropic.Op.inv q13 q17) q21 (Tropic.Op.divRow q13 q16 q17) (Tropic.Step.cmp_link _ q37 _ _ q124 q98) q223
                                                 have q225 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q32 26 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q32 33 _ 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 12 q21 31 rfl rfl)
                                                   (Tropic.Op.divRow q13 q16 q17) q224
                                                 have q227 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 26 q16 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (Settings.q_log q3)
                                                   (Tropic.Step.cmp_link _ q37 _ _ q124 q98) (Tropic.Mag.rightMark _ _ _ _ q219)
                                                 have q228 := Tropic.Mag.ofUnit _ _ q215 _ (@Tropic.Mag.negUnit q13 q32 _ (@Tropic.Mag.ofPow q13 q32 _ _ (@Tropic.spot_intro q13 q32 34 _ 31 rfl rfl) _ _
                                                   (@Tropic.spot_intro q13 q32 31 _ 31 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q13 q4 _ q23 q210)))
                                                 have q234 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl)
                                                 have q235 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q215 _ q234) _ (@Tropic.Mag.plus q13 q32 q215 _ (@Tropic.Mag.marked q13 q32 q215 q28 _ q127 (@Tropic.Mag.rightMark q13 q215 _ q28
                                                   (Tropic.Mag.leftMark _ _ _ _ q218))) _ (@Tropic.Mag.weak q13 q32 q215 q37 q28 _ (Tropic.spot_intro q13 q32 24 q28 31 rfl rfl) _ _ q127 (Tropic.Step.cost_lb q13 q28)
                                                   (Tropic.Step.cmp_z _ _ _ _ q126) (Tropic.Mag.twoMark q13 q215)))
                                                 have q236 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 24 q28 31 rfl rfl) q126 q43 _ q235
                                                   (@Tropic.checked q13 q32 _ 31 rfl rfl)
                                                 have q237 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@wide z s x k) c))
                                                 have q241 := fun (q239 : ¬Tropic.Good q13 true false q23) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q239)
                                                 have q242 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (Classical.byContradiction q241)
                                                 have q243 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q32 _ q27 _ q81) (Tropic.Pack.spot (Nat.pow 31 18)) q242
                                                 have q247 := fun (q238 : ¬Tropic.Cmp q13 q37 q27 x) => have q244 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q32 7 x 31 rfl rfl) q238 :);
                                                   have q245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q244 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) q195 :);
                                                   (Tropic.Lin.finish q13 q32 true q27 true (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.spot_intro q13 q32 22 q27 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21)))) (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21)))))) (Tropic.Pack.spot
                                                      (Nat.pow 31 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))))) (Tropic.Lin.plus _ _ _ _ _ q243 _ q245) 0
                                                      (@Tropic.checked q13 q32 _ 31 rfl rfl) q201 :)
                                                 have q248 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q247) q173
                                                 have q249 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 7 x 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) q237 q248 (@Tropic.Mag.rightMark q13 q215 _ _ q218)
                                                 have q250 := Tropic.Mag.plus _ _ _ _ q249 _ (@Tropic.Mag.plus q13 q32 q215 _ (@Tropic.Mag.weak q13 q32 q215 q37 q26 _ (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) q27 _
                                                   (Tropic.spot_intro q13 q32 22 q27 31 rfl rfl) (Classical.byContradiction q167) (Tropic.Step.cmp_z _ _ _ _ q135) (Tropic.Mag.twoMark q13 q215)) _ (@Tropic.Mag.weak q13 q32 q215 q37 q27 _
                                                   (Tropic.spot_intro q13 q32 22 q27 31 rfl rfl) x _ (Tropic.spot_intro q13 q32 7 x 31 rfl rfl) (Classical.byContradiction q247) q173 (Tropic.Mag.twoMark q13 q215)))
                                                 have q251 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 21 q26 31 rfl rfl) q91 q43 _ q250
                                                   (@Tropic.checked q13 q32 _ 31 rfl rfl)
                                                 have q253 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q215 _ q31 (@Tropic.Mag.leftMark q13 q215 _ _ (@Tropic.Mag.rootMark q13 q215)))
                                                 have q254 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 35 q30 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                   (Tropic.Step.cmp_z _ _ _ _ q41) q253
                                                 have q255 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 35 q30 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                   (@Params.gaps_d q2))) q43 _ q254 (@Tropic.checked q13 q32 _ 31 rfl rfl)
                                                 have q256 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                 have q257 := @Iff.mp _ (¬Tropic.Cmp q13 q42 q31 q23) (@Iff.refl _) (And.left (And.right q256))
                                                 have q258 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q32 37 _ 31 rfl rfl) (@Tropic.Mag.rightMark q13 q215 _ q31 (@Tropic.Mag.leftMark q13 q215 _ _
                                                   (@Tropic.Mag.rootMark q13 q215)))
                                                 have q259 := Tropic.Mag.plus _ _ _ _ q258 _ (@Tropic.Mag.weak q13 q32 q215 q37 q31 _ (Tropic.spot_intro q13 q32 36 q31 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q32 37 _ 31 rfl rfl)
                                                   (@Tropic.Step.cost_lb q13 q31) (@Tropic.Step.cmp_z q13 q42 q31 q23 q257) (Tropic.Mag.twoMark q13 q215))
                                                 have q260 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q215 _ q234) _ q259
                                                 have q261 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 36 q31 31 rfl rfl) q257 q43 _ q260
                                                   (@Tropic.checked q13 q32 _ 31 rfl rfl)
                                                 have q263 := Tropic.Mag.weak _ _ _ q37 _ _ (@Tropic.spot_intro q13 q32 38 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q32 39 _ 31 rfl rfl) (@Tropic.Step.cost_lb q13 _)
                                                   (@Tropic.Step.cmp_z q13 q31 _ q23 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q256)))) (Tropic.Mag.twoMark q13 q215)
                                                 have q264 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 q32 q215 _ _ (@Tropic.spot_intro q13 q32 39 _ 31 rfl rfl) (@Tropic.Mag.rightMark q13 q215 _ _
                                                   (@Tropic.Mag.rootMark q13 q215))) _ q263
                                                 have q265 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q215 _ q234) _ q264
                                                 have q266 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q32 38 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                   (And.right q256))) q43 _ q265 (@Tropic.checked q13 q32 _ 31 rfl rfl)
                                                 have q268 := Tropic.Lin.rzPlus _ _ _ q79 _ (@Tropic.Lin.rzNeg q13 q32 _ (@Tropic.Lin.radd q13 q32 _ _ (@Tropic.spot_intro q13 q32 40 _ 31 rfl rfl) q6 _
                                                   (Tropic.spot_intro q13 q32 9 q6 31 rfl rfl) q18 _ (Tropic.spot_intro q13 q32 4 q18 31 rfl rfl) (@Tropic.Op.subRow q13 q18 q6)))
                                                 have q269 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q32 _ q52) _ q268
                                                 have q270 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q13 q32 _ (@Tropic.Lin.rzNeg q13 q32 _ q51) _ (@Tropic.Lin.radd q13 q32 q10 _ (Tropic.spot_intro q13 q32 6 q10 31 rfl rfl) x _
                                                   (Tropic.spot_intro q13 q32 7 x 31 rfl rfl) q9 _ (Tropic.spot_intro q13 q32 5 q9 31 rfl rfl) (@Tropic.Op.subRow q13 q9 x))) _ q269
                                                 have q285 := @Iff.mp (q8 ≤ q22) (Tropic.Good q13 true true (Tropic.Op.sub q13 q18 q22)) (Tropic.Op.leSub q13 q18 q22) (@And.right _ _ (@And.right _ _ (@Params.fare_step_trigger q2 q5 q6)))
                                                 have q286 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q13 q32 14 _ 31 rfl rfl) q285
                                                 have q303 := fun (q1 : ¬AlmostLE q4 q9 x) => have q39 := (fun (q38 : ¬Tropic.Cmp q13 q4 q23 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q39) q43 :); have q220 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 2 q11 31 rfl rfl)
                                                   (Classical.byContradiction q39) q43 (Tropic.Mag.leftMark _ _ _ _ q219) :); have q226 := (Tropic.Mag.plus _ _ _ _ q220 _ (Tropic.Mag.ofUnit _ _ q215 _ q225) :); have q273 := (fun
                                                   (q271 : Tropic.Cmp q13 q37 q11 q19) => Tropic.Step.cmp_link _ _ _ _ q271 q44 (Classical.byContradiction q73) :); have q274 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (Tropic.spot_intro q13 q32 8 q19 31 rfl rfl) q273 :); have q279 := (fun (q267 : ¬Tropic.Cmp q13 q37 q11 (q8 - q6)) => have q275 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                   (@Tropic.spot_intro q13 q32 40 _ 31 rfl rfl) q267 :); have q276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 8)) q274 (Tropic.Pack.spot (Nat.pow 31 40)) q275 :);
                                                   have q277 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q270) _ q276 :); (Tropic.Lin.finish q13 q32 false q11 false (Tropic.Pack.spot (Nat.pow 31 2))
                                                   (Tropic.spot_intro q13 q32 2 q11 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
                                                   (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot
                                                   (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8))
                                                   (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9))
                                                   (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 40))
                                                   (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 40)))) q277 0
                                                   (@Tropic.checked q13 q32 _ 31 rfl rfl) q44 :) :); have q280 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q279) q44 :); have q281 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                   (@Tropic.spot_intro q13 q32 40 _ 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hk) q280 _ (@Tropic.Mag.plus q13 q32 q215 _ q220 _
                                                   (@Tropic.Mag.weak q13 q32 q215 q37 q11 _ (Tropic.spot_intro q13 q32 2 q11 31 rfl rfl) _ _ (@Tropic.spot_intro q13 q32 40 _ 31 rfl rfl) (Classical.byContradiction q279) q44
                                                   (Tropic.Mag.twoMark q13 q215))) (@Tropic.checked q13 q32 _ 31 rfl rfl) :); have q283 := (fun (q208 : Tropic.Cmp q13 q37 q11 q21) => have q229 := (Tropic.Mag.weak _ _ _ _ _ _
                                                   (Tropic.spot_intro q13 q32 2 q11 31 rfl rfl) _ _ (Tropic.spot_intro q13 q32 12 q21 31 rfl rfl) q208 q44 (Tropic.Mag.twoMark q13 q215) :); have q230 := (Tropic.Mag.plus _ _ _ _
                                                   (@Tropic.Mag.times q13 q32 q215 _ (@Tropic.Mag.strong q13 q32 q215 q4 q23 _ (Tropic.spot_intro q13 q32 18 q23 31 rfl rfl) _ _
                                                   (@Tropic.spot_intro q13 q32 34 _ 31 rfl rfl) q210 q43) 4) _ q229 :); have q231 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q227 _ q228) _ q230 :);
                                                   have q232 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q217 _ q226) _ q231 :); have q233 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 q32 31 _ 31 rfl rfl) _ _
                                                   (Tropic.spot_intro q13 q32 32 q17 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))) q212 _ q232 (@Tropic.checked q13 q32 _ 31 rfl rfl) :);
                                                   have q252 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q233 q236) q251 :); have q262 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q252 q255) q261 :);
                                                   have q282 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q262 q266) q281 :); (Tropic.Mag.finish _ _ q282 :) :); have q284 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                   (Tropic.spot_intro q13 q32 12 q21 31 rfl rfl) q283 :); have q287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q284 (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 14))) q286 :); have q288 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q207 _ q287 :); have q290 := (fun
                                                   (q49 : ¬Tropic.Good q13 true true q11) => Tropic.Lin.finish q13 q32 true q11 true (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q13 q32 2 q11 31 rfl rfl) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 7)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot
                                                   (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 31 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q288) 0
                                                   (@Tropic.checked q13 q32 _ 31 rfl rfl) q49 :); have q292 := (fun (q48 : Tropic.Promo q13 true q15 q11) => Tropic.Step.promo_sign _ _ _ _ q48 (Classical.byContradiction q290) :);
                                                   have q293 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q32 2 q11 31 rfl rfl) q292 :); have q294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q47
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q293 :); have q295 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q32 _ q15 _ (Tropic.Lin.rzNeg _ _ _ q33)) _ q294 :);
                                                   have q297 := (fun (q45 : ¬Tropic.Good q13 true true q15) => Tropic.Lin.finish q13 q32 true q15 true (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.spot_intro q13 q32 0 q15 31 rfl rfl)
                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) q295 0 (@Tropic.checked q13 q32 _ 31 rfl rfl) q45 :);
                                                   have q298 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q13 q10 q14) (Classical.byContradiction q297) :); have q299 := (fun (q36 : Tropic.Cmp q13 q37 q11 q15) =>
                                                   Tropic.Step.cmp_link _ _ _ _ q36 q44 q298 :); have q300 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q32 0 q15 31 rfl rfl) q299 :);
                                                   have q301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q35 (Tropic.Pack.spot (Nat.pow 31 0)) q300 :);
                                                   (Tropic.Lin.finish q13 q32 false q11 false (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1))
                                                      (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q301) 0 (@Tropic.checked q13 q32 _ 31 rfl rfl) q44 :)
                                                 exact Classical.byContradiction q303))
  rw [z.ev_self a.live] at ar
  have le := ar.grade ⊤ ⊥
  rw [Hom.id_stop,Hom.id_pass] at le
  simp [sec_vol] at le
  rw [a.rent_eq c]
  have ed := c.vol_canon
  rw [add_sub_assoc] at ed
  exact byCosts (z := z) (a := 0) (v := s.mu * s.nu) (by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := z.toSettings
                                                          let q3 := Scale.v q2.r
                                                          let q4 := -(Slot.mu s * Slot.nu s) + Slot.mu s * Slot.nu s
                                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                          let q7 := 0 - q4
                                                          have q8 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => -(Slot.mu s * Slot.nu s)) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q6 2
                                                            (fun h => Tropic.Step.zero q6) (Tropic.fork q6 3 (fun h => q4) fun h => q7)) }) 0 (-(Slot.mu s * Slot.nu s)) 11 rfl rfl
                                                          have q9 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => -(Slot.mu s * Slot.nu s)) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q6 2
                                                            (fun h => Tropic.Step.zero q6) (Tropic.fork q6 3 (fun h => q4) fun h => q7)) }) 1 (Slot.mu s * Slot.nu s) 11 rfl rfl
                                                          have q10 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => -(Slot.mu s * Slot.nu s)) fun h => Slot.mu s * Slot.nu s) (Tropic.fork q6 2
                                                            (fun h => Tropic.Step.zero q6) (Tropic.fork q6 3 (fun h => q4) fun h => q7)) }) 3 q4 11 rfl rfl
                                                          have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)
                                                          have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ q7 _ (@Tropic.spot_intro q6 _ 4 q7 11 rfl rfl) q4 _ q10 _ _ (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl)
                                                            (@Tropic.Op.subRow q6 _ q4))
                                                          have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                                          have q14 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl) (Tropic.Op.negRow q6 (Slot.mu s * Slot.nu s))
                                                          have q15 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q13)
                                                          let q17 := Tropic.Step.one q6
                                                          have q19 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                          have q20 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q17) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                          have q21 := Tropic.Step.cmp_link q6 q3 q2.bar q17 (And.left q19) (Tropic.Step.cmp_z _ _ _ _ q20)
                                                          have q24 := fun (q1 : ¬AlmostEq q3 0 q4) => have q18 := (fun (q16 : ¬Tropic.Cmp q6 q3 q17 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q22 := (Tropic.Step.cmp_link _ _ _ _
                                                            (Classical.byContradiction q18) q21 :); (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => -(Slot.mu s * Slot.nu s)) fun h =>
                                                                                                                               Slot.mu s * Slot.nu s) (Tropic.fork q6 2 (fun h => Tropic.Step.zero q6) (Tropic.fork q6 3 (fun h => q4) fun h =>
                                                                                                       q7)) }) false q7 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                       (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 11 2))))))) q15 0 (@Tropic.checked q6 _ _ 11 rfl rfl) q22 :)
                                                          exact Classical.byContradiction q24)) ed
    (spread hk (by (set_option backward.isDefEq.respectTransparency false in
                    let q2 := z.toParams
                    let q3 := q2.toSettings
                    let q4 := q3.G
                    have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                    have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                    let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                    let q8 := Scale.v q3.u
                    let q9 := q3.bar
                    let q10 := Tropic.Step.one q7
                    have q11 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                    let q12 := Scale.v q3.r
                    have q13 := Tropic.Step.cmp_link q7 q12 q9 q10 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q11)
                    let q15 := Tropic.Step.zero q7
                    have q17 := fun (q14 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7
                      (Slot.t s) true q14)
                    let q19 := HB.ell (Slot.I s)
                    have q21 := fun (q18 : Tropic.Good q7 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q15 q19) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q7 q19 true q18)
                    let q22 := Slot.t s * Slot.ell s
                    have q23 := Tropic.Step.prod_nz q7 (Slot.t s) q19 q22 rfl q17 q21
                    let q24 := HB.a (Slot.I s)
                    let q25 := Tropic.Op.inv q7 q24
                    let q26 := Slot.mu s / Slot.a s
                    let q27 := HPrime.log q3.q
                    let q28 := Params.slotCap q2
                    let q29 := Params.floorWide q2
                    let q30 := Scale.v (Params.d q2)
                    let q31 := Scale.v q3.h
                    let q32 := Scale.v q4
                    have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                    let q34 := Tropic.Op.sub q7 (1 / 2) q27
                    let q35 := Tropic.Op.sub q7 (Slot.nu s) q26
                    let q36 := Slot.mu s / Slot.b s
                    let q37 := Tropic.Op.sub q7 q36 (Slot.nu s)
                    let q38 := HB.b (Slot.I s)
                    let q39 : (Tropic.Basis q7) := { base := 27, env := Tropic.fork q7 14 (Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q10) (Tropic.fork q7 1 (fun h => Slot.nu s) fun h => Slot.t s)) (Tropic.fork q7 4
                                                       (Tropic.fork q7 3 (fun h => q19) fun h => q22) (Tropic.fork q7 5 (fun h => q25) fun h => q26))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7 (fun h => q27) fun h =>
                                                       Tropic.Step.cost q7 q28) (Tropic.fork q7 9 (fun h => q28) fun h => q29)) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => Tropic.Step.cost q7 q29) fun h => q30) (Tropic.fork q7 13
                                                       (fun h => Tropic.Step.cost q7 q30) fun h => q9)))) (Tropic.fork q7 22 (Tropic.fork q7 18 (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => q31) fun h => Tropic.Step.cost q7 q31)
                      (Tropic.fork q7 17 (fun h => q32) fun h => Tropic.Step.cost q7 q32)) (Tropic.fork q7 20 (Tropic.fork q7 19 (fun h => Tropic.Op.inv q7 2) fun h => 1 / 2) (Tropic.fork q7 21 (fun h => q34) fun h =>
                      Tropic.Op.sub q7 q10 q19))) (Tropic.fork q7 26 (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h => q35) fun h => q37) (Tropic.fork q7 25 (fun h => q36) fun h => Tropic.Op.sub q7 q38 q24)) (Tropic.fork q7 28
                      (Tropic.fork q7 27 (fun h => q24) fun h => q38) (Tropic.fork q7 29 (fun h => Tropic.Op.sub q7 q25 q28) fun h => Tropic.Op.sub q7 (Slot.t s) q28)))) }
                    have q40 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q39 2 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 3 q19 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 4 q22 27 rfl rfl) (@Eq.refl (NSA.Obj.El
                      (fixed ℝ)) q22) q23
                    let q41 := Tropic.Mag.join q7 q32 q8
                    let q42 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q41 q28) q29) q30) q12) q31
                    have q45 := fun (q43 : Tropic.Good q7 false false q25) => @Iff.mp (0 < q24) (¬Tropic.Good q7 true true q24) (Tropic.Op.ltNot q7 q15 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q24 q25 rfl _ _)
                      (@Tropic.Step.of_zero q7 q25 _ q43))
                    have q46 := Tropic.Step.prod_nz _ q22 _ q26 (Tropic.Op.divRow q7 q22 q24) q23 q45
                    have q47 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q39 4 q22 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 5 q25 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) (Tropic.Op.divRow q7 q22 q24) q46
                    have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q40) _ (Tropic.Mag.ofUnit _ _ q42 _ q47)
                    have q50 := Tropic.spot_intro q7 q39 19 (Tropic.Op.inv q7 2) 27 rfl rfl
                    have q51 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                    have q52 := Tropic.Lin.rscale _ _ _ _ q50 _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ q51
                    have q53 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q10 2) (Tropic.Op.oneRow q7)
                    have q54 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q39 20 (1 / 2) 27 rfl rfl) _ _ q50 _ _ q53
                    have q55 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzTimes _ _ _ q54 2)
                    have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q39 _ (@Tropic.Lin.radd q7 q39 q34 _ (@Tropic.spot_intro q7 q39 21 q34 27 rfl rfl) q27 _ (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) _ _
                      (Tropic.spot_intro q7 q39 20 (1 / 2) 27 rfl rfl) (@Tropic.Op.subRow q7 _ q27)) 2) _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 22 _ 27 rfl rfl) q19 _
                      (Tropic.spot_intro q7 q39 3 q19 27 rfl rfl) q10 _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) (@Tropic.Op.subRow q7 q10 q19)))
                    have q57 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q56)
                    have q60 := @Iff.mp _ (Tropic.Good q7 true true q34) (Tropic.Op.leSub q7 (1 / 2) q27) (@And.left _ _ (@HPrime.log_bounds _))
                    have q61 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q39 21 q34 27 rfl rfl) q60
                    have q62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21))) q61 2
                    have q65 := fun (q63 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q10 q19)) => @Iff.mp (q19 < 1) _ (Tropic.Op.ltNot q7 q19 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q19)
                      (@Tropic.Step.sign_cover q7 _ q63))
                    have q66 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q7 q39 22 _ 27 rfl rfl) (Classical.byContradiction q65)
                    have q67 := Tropic.Lin.plus _ _ _ _ _ q62 (Tropic.Pack.spot (Nat.pow 27 22)) q66
                    have q70 := fun (q49 : ¬Tropic.Promo q7 true q19 q27) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) q49 :); have q59 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 27 7))) q58 2 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q59) _ q67 :);
                      (Tropic.Lin.finish q7 q39 true q19 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q7 q39 3 q19 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 19)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                         (Nat.pow 27 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 19)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21))
                         (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot
                         (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 27 21))) 2) (Tropic.Pack.spot (Nat.pow 27 22)))) q68 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q15 q19) (HB.ell_pos (Slot.I s))) :)
                    have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
                    let q72 := Tropic.Step.two q7
                    have q73 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q42 _ q12 (@Tropic.Mag.leftMark q7 q42 _ q31 (@Tropic.Mag.rootMark q7 q42)))
                    have q74 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q73)
                    have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) (Settings.q_log q3) (Tropic.Step.cmp_link _ q72 _ _ q71 q21)
                      (Tropic.Mag.rightMark _ _ _ _ q74)
                    have q76 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q73)
                    have q77 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 8 _ 27 rfl rfl) q76
                    have q78 := Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.times _ _ _ _ q77 2)
                    have q79 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q28 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                    have q80 := Tropic.Mag.weak _ _ _ q72 _ _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 8 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q28) (Tropic.Step.cmp_z _ _ _ _ q79)
                      (Tropic.Mag.twoMark q7 q42)
                    have q81 := Tropic.Mag.weak _ _ _ q72 _ _ (Tropic.spot_intro q7 q39 3 q19 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) q71 q21 (Tropic.Mag.twoMark q7 q42)
                    have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q80 2) _ q81
                    have q83 := Tropic.spot_intro q7 q39 1 (Slot.nu s) 27 rfl rfl
                    have q85 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 q35 _ (@Tropic.spot_intro q7 q39 23 q35 27 rfl rfl) q26 _ (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) _ _ q83
                      (@Tropic.Op.subRow q7 _ q26)))
                    let q88 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q41 q30) q12) q31) q28) q29
                    have q89 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q88)
                    have q90 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q89)
                    have q91 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q90)
                    have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) (Settings.q_log q3) (Tropic.Step.cmp_link _ q72 _ _ q71 q21)
                      (Tropic.Mag.rightMark _ _ _ _ q91)
                    have q93 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 8 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q88 _ q28 q89)
                    have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q93 2) _ (@Tropic.Mag.times q7 q39 q88 _ (@Tropic.Mag.weak q7 q39 q88 q72 q28 _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) _ _
                      (@Tropic.spot_intro q7 q39 8 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q28) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.twoMark q7 q88)) 2)
                    have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q39 _ _ (@Tropic.Mag.ofUnit q7 q39 _ _ q40) _ (@Tropic.Mag.ofUnit q7 q39 _ _ q47)) _ (Tropic.Mag.plus _ _ _ _ q92 _ q94)
                    have q98 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x k) c))
                    have q99 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q25 q28)) (Tropic.Op.leSub q7 q25 q28) q98
                    have q100 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q7 q39 29 _ 27 rfl rfl) q99
                    have q105 := fun (q103 : Tropic.Good q7 true true q25) => @Iff.mp (0 < q24) (¬Tropic.Good q7 true true q24) (Tropic.Op.ltNot q7 q15 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q24 q25 rfl _ _) q103)
                    have q107 := fun (q96 : ¬Tropic.Promo q7 true q25 q28) => have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q96 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 27 9))) q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))) q100 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q39 _ q25 _ (@Tropic.Lin.radd q7 q39 _ _
                      (@Tropic.spot_intro q7 q39 29 _ 27 rfl rfl) q28 _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q25 _ (Tropic.spot_intro q7 q39 5 q25 27 rfl rfl) (@Tropic.Op.subRow q7 q25 q28))) _ q101 :);
                      (Tropic.Lin.finish q7 q39 true q25 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q7 q39 5 q25 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29))
                         (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 27 29))))) q102 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) q105 :)
                    have q108 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q107)
                    have q109 := Tropic.Mag.weak q7 q39 q88 q72 q25 (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q7 q39 5 q25 27 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q108 q45
                      (Tropic.Mag.twoMark q7 q88)
                    have q111 := Tropic.Lin.ofZero _ _ true q35 _ (@Tropic.Lin.rzPlus q7 q39 _ (@Tropic.Lin.radd q7 q39 q37 _ (@Tropic.spot_intro q7 q39 24 q37 27 rfl rfl) _ _ q83 q36 _ (@Tropic.spot_intro q7 q39 25 q36 27 rfl rfl)
                      (@Tropic.Op.subRow q7 q36 _)) _ (@Tropic.Lin.radd q7 q39 q35 _ (Tropic.spot_intro q7 q39 23 q35 27 rfl rfl) q26 _ (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) _ _ q83 (@Tropic.Op.subRow q7 _ q26)))
                    have q115 := fun (q113 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q113)
                    have q118 := fun (q116 : ¬Tropic.Good q7 true false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q7 true true q19) (Tropic.Op.ltNot q7 q15 q19) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q116)
                    have q119 := Tropic.Step.prod_sign q7 (Slot.t s) q19 q22 rfl false false (Classical.byContradiction q115) (Classical.byContradiction q118)
                    let q120 := Tropic.Op.inv q7 q38
                    have q122 := Tropic.Lin.ofZero _ _ true q38 _ (@Tropic.Lin.rzNeg q7 q39 _ (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 26 _ 27 rfl rfl) q24 _ (@Tropic.spot_intro q7 q39 27 q24 27 rfl rfl) q38 _
                      (Tropic.spot_intro q7 q39 28 q38 27 rfl rfl) (@Tropic.Op.subRow q7 q38 q24)))
                    have q125 := fun (q123 : ¬Tropic.Good q7 true false q25) => @Iff.mp (0 < q24) (¬Tropic.Good q7 true true q24) (Tropic.Op.ltNot q7 q15 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q24 q25 rfl _ _)
                      (@Tropic.Step.sign_cover q7 q25 q123))
                    have q126 := Iff.mp (Tropic.Step.inv_good q7 q24 q25 rfl true false) (Classical.byContradiction q125)
                    have q127 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q7 q39 27 q24 27 rfl rfl) q126
                    have q130 := fun (q128 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q38 q24)) => Iff.mp (Tropic.Op.ltNot q7 q24 q38) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q38 q24) (@Tropic.Step.sign_cover q7 _ q128))
                    have q131 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (@Tropic.spot_intro q7 q39 26 _ 27 rfl rfl) (Classical.byContradiction q130)
                    have q132 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 27)) q127 (Tropic.Pack.spot (Nat.pow 27 26)) q131
                    have q134 := fun (q121 : ¬Tropic.Good q7 true false q38) => Tropic.Lin.finish q7 q39 true q38 false (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.spot_intro q7 q39 28 q38 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27))
                      (Tropic.Pack.spot (Nat.pow 27 26)))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q132) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) q121
                    have q135 := Iff.mpr (Tropic.Step.inv_good q7 q38 q120 rfl true false) (Classical.byContradiction q134)
                    have q136 := Tropic.Step.prod_sign q7 q22 q120 q36 (Tropic.Op.divRow q7 q22 q38) false false q119 q135
                    have q137 := fun (q112 : Tropic.Promo q7 false q35 q36) => Tropic.Step.promo_sign _ _ _ _ q112 q136
                    have q138 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q39 25 q36 27 rfl rfl) q137
                    have q139 := Tropic.Lin.plus _ _ _ _ _ q111 (Tropic.Pack.spot (Nat.pow 27 25)) q138
                    have q140 := @Iff.mp _ (Tropic.Good q7 true true q37) (Tropic.Op.leSub q7 q36 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                    have q141 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q7 q39 24 q37 27 rfl rfl) q140
                    have q154 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x k) c))
                    have q155 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q28)) (Tropic.Op.leSub q7 (Slot.t s) q28) q154
                    have q156 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q7 q39 30 _ 27 rfl rfl) q155
                    have q160 := fun (q152 : ¬Tropic.Cmp q7 q72 (Slot.t s) q28) => have q153 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q152 :); have q157 := (Tropic.Lin.plus _ _ _ _
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q39 _ _ _
                      (@Tropic.Lin.radd q7 q39 _ _ (@Tropic.spot_intro q7 q39 30 _ 27 rfl rfl) q28 _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 2 (Slot.t s) 27 rfl rfl)
                      (@Tropic.Op.subRow q7 _ q28))) _ q157 :); (Tropic.Lin.finish q7 q39 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q7 q39 2 (Slot.t s) 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 30)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))))) q158 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) (@Iff.mp _ _
                      (Tropic.Op.ltNot q7 q15 (Slot.t s)) (Slot.t_pos s)) :)
                    have q161 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 2 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) (Classical.byContradiction q160) q17 (Tropic.Mag.twoMark q7 q88)
                    have q165 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl)
                    have q166 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q90)
                    have q167 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 13 _ 27 rfl rfl) q166
                    have q168 := @Iff.mp _ (¬Tropic.Cmp q7 q29 q30 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                    have q169 := Tropic.Mag.weak _ _ _ q72 _ _ (Tropic.spot_intro q7 q39 12 q30 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 13 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q30) (Tropic.Step.cmp_z _ _ _ _ q168)
                      (Tropic.Mag.twoMark q7 q88)
                    have q170 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q165) _ (Tropic.Mag.plus _ _ _ _ q167 _ q169)
                    have q171 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 12 q30 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Params.gaps_d q2))) q13 _ q170
                      (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q172 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 14 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q7 q88 _ q12 q90)
                    have q173 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 14 q9 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q13 _ q172
                      (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q175 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 16 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q88 _ q31 (Tropic.Mag.leftMark _ _ _ _ q89))
                    have q176 := @Iff.mp _ (¬Tropic.Cmp q7 q12 q31 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                    have q177 := Tropic.Mag.weak _ _ _ q72 _ _ (Tropic.spot_intro q7 q39 15 q31 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 16 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q31) (Tropic.Step.cmp_z _ _ _ _ q176)
                      (Tropic.Mag.twoMark q7 q88)
                    have q178 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q165) _ (Tropic.Mag.plus _ _ _ _ q175 _ q177)
                    have q179 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 15 q31 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q13 _ q178
                      (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q180 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 18 _ 27 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q91)
                    have q181 := @Iff.mp _ (¬Tropic.Cmp q7 q31 q32 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))
                    have q182 := Tropic.Mag.weak _ _ _ q72 _ _ (Tropic.spot_intro q7 q39 17 q32 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 18 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q32) (Tropic.Step.cmp_z _ _ _ _ q181)
                      (Tropic.Mag.twoMark q7 q88)
                    have q183 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q165) _ (Tropic.Mag.plus _ _ _ _ q180 _ q182)
                    have q184 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 17 q32 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q5))) q13 _ q183
                      (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q186 := @Iff.mp _ (¬Tropic.Cmp q7 q28 q29 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                    have q187 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 11 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q88 _ q29 (Tropic.Mag.rootMark q7 q88))
                    have q188 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q29 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                    have q189 := Tropic.Mag.weak _ _ _ q72 _ _ (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 11 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q29) (Tropic.Step.cmp_z _ _ _ _ q188)
                      (Tropic.Mag.twoMark q7 q88)
                    have q190 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q165) _ (Tropic.Mag.plus _ _ _ _ q187 _ q189)
                    have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) q186 q13 _ q190 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q201 := Tropic.checked q7 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 27 7)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))))) 27 rfl rfl
                    have q204 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q165) _ (@Tropic.Mag.plus q7 q39 q42 _ (@Tropic.Mag.marked q7 q39 q42 q29 _ (@Tropic.spot_intro q7 q39 11 _ 27 rfl rfl)
                      (@Tropic.Mag.rightMark q7 q42 _ q29 q73)) _ (@Tropic.Mag.weak q7 q39 q42 q72 q29 _ (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 11 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q29)
                      (Tropic.Step.cmp_z _ _ _ _ q188) (Tropic.Mag.twoMark q7 q42)))
                    have q205 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 10 q29 27 rfl rfl) q186 q13 _ q204 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q206 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q42 _ q12 (@Tropic.Mag.leftMark q7 q42 _ q31 (@Tropic.Mag.rootMark q7 q42)))
                    have q207 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 13 _ 27 rfl rfl) q206
                    have q208 := Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.weak q7 q39 q42 q72 q30 _ (Tropic.spot_intro q7 q39 12 q30 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 13 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q30)
                      (Tropic.Step.cmp_z _ _ _ _ q168) (Tropic.Mag.twoMark q7 q42))
                    have q209 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q165) _ q208
                    have q210 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 12 q30 27 rfl rfl) q168 q13 _ q209 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q212 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 14 q9 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q7 q42 _ q12
                      (@Tropic.Mag.leftMark q7 q42 _ q31 (@Tropic.Mag.rootMark q7 q42)))
                    have q213 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 14 q9 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q13 _ q212
                      (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q214 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q39 16 _ 27 rfl rfl) (@Tropic.Mag.rightMark q7 q42 _ q31 (@Tropic.Mag.rootMark q7 q42))
                    have q215 := Tropic.Mag.plus _ _ _ _ q214 _ (@Tropic.Mag.weak q7 q39 q42 q72 q31 _ (Tropic.spot_intro q7 q39 15 q31 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 16 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q31)
                      (Tropic.Step.cmp_z _ _ _ _ q176) (Tropic.Mag.twoMark q7 q42))
                    have q216 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q165) _ q215
                    have q217 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 15 q31 27 rfl rfl) q176 q13 _ q216 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q219 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q42 _ q165) _ (@Tropic.Mag.plus q7 q39 q42 _ (@Tropic.Mag.marked q7 q39 q42 q32 _ (@Tropic.spot_intro q7 q39 18 _ 27 rfl rfl)
                      (@Tropic.Mag.leftMark q7 q42 q32 q8 q74)) _ (@Tropic.Mag.weak q7 q39 q42 q72 q32 _ (Tropic.spot_intro q7 q39 17 q32 27 rfl rfl) _ _ (@Tropic.spot_intro q7 q39 18 _ 27 rfl rfl) (Tropic.Step.cost_lb q7 q32)
                      (Tropic.Step.cmp_z _ _ _ _ q181) (Tropic.Mag.twoMark q7 q42)))
                    have q220 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ (Tropic.spot_intro q7 q39 17 q32 27 rfl rfl) q181 q13 _ q219 (@Tropic.checked q7 q39 _ 27 rfl rfl)
                    have q222 := fun (q1 : ¬Scale.Mod q4 (Slot.nu s)) => have q193 := (fun (q87 : Tropic.Cmp q7 q72 (Slot.nu s) q35) => have q147 := (fun (q144 : Tropic.Good q7 true false q35) => have q145 := (Tropic.Step.sign_zero _ _ q144
                      (@Iff.mp _ _ (@Tropic.Op.leSub q7 _ q26) (@And.right _ _ (Slot.nu_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ q87 (Tropic.Step.cmp_z q7 q32 (Slot.nu s) q10 q1) q145 :) :); have q149 := (fun
                      (q110 : ¬Tropic.Cmp q7 q72 q35 q26) => have q142 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) q110 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                      (Nat.pow 27 24))) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q142 :); (Tropic.Lin.finish q7 q39 true q35 false (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.spot_intro q7 q39 23 q35 27 rfl rfl)
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))
                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.spot (Nat.pow 27 25))) (Tropic.Pack.plus
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q139 _ q143) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) q147 :) :);
                      have q150 := (Tropic.Step.cmp_link _ _ _ _ q87 (Tropic.Step.cmp_z q7 q32 (Slot.nu s) q10 q1) :); have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q39 23 q35 27 rfl rfl) _ _
                      (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) (Classical.byContradiction q149) q150 (Tropic.Mag.twoMark q7 q88) :); have q162 := (Tropic.Mag.plus _ _ _ _ q109 _ (Tropic.Mag.plus _ _ _ _ q151 _ q161) :);
                      have q163 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q39 q88 _ (@Tropic.Mag.weak q7 q39 q88 q72 q19 _ (Tropic.spot_intro q7 q39 3 q19 27 rfl rfl) q27 _ (Tropic.spot_intro q7 q39 7 q27 27 rfl rfl) q71 q21
                      (@Tropic.Mag.twoMark q7 q88)) _ (@Tropic.Mag.weak q7 q39 q88 q72 _ _ q83 q35 _ (Tropic.spot_intro q7 q39 23 q35 27 rfl rfl) q87 (@Tropic.Step.cmp_z q7 q32 _ q10 q1) (@Tropic.Mag.twoMark q7 q88))) _ q162 :);
                      have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ q83 q1 q13 _ (Tropic.Mag.plus _ _ _ _ q95 _ q163) (@Tropic.checked q7 q39 _ 27 rfl rfl) :);
                      have q174 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q164 q171) q173 :); have q185 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q174 q179) q184 :); have q192 := (Tropic.Mag.joinOut _ _ _ _
                      (Tropic.Mag.joinOut _ _ _ _ q185 q191) (@Tropic.Mag.forceOut q7 q39 q88 q29 q10 _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) q30 _ (Tropic.spot_intro q7 q39 12 q30 27 rfl rfl) q168 q13 _ q170
                      (@Tropic.checked q7 q39 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q192 :) :); have q194 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q39 23 q35 27 rfl rfl) q193 :); have q197 := (fun
                      (q84 : ¬Tropic.Cmp q7 q72 (Slot.nu s) q26) => have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) q84 :); have q195 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                      (Nat.pow 27 6)) q86 (Tropic.Pack.spot (Nat.pow 27 23)) q194 :); (Tropic.Lin.finish q7 q39 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 27 1)) q83 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                      (Nat.pow 27 23)))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q195) 0 (@Tropic.checked q7 q39 _ 27 rfl rfl) (Tropic.Step.cmp_z q7 q32 (Slot.nu s) q10 q1) :) :); have q198 := (Tropic.Mag.weak _ _ _ _ _ _ q83 _ _
                      (Tropic.spot_intro q7 q39 6 q26 27 rfl rfl) (Classical.byContradiction q197) (Tropic.Step.cmp_z q7 q32 (Slot.nu s) q10 q1) (Tropic.Mag.twoMark q7 q42) :); have q199 := (Tropic.Mag.plus _ _ _ _ q198 _
                      (@Tropic.Mag.plus q7 q39 q42 _ (@Tropic.Mag.weak q7 q39 q42 q72 q25 _ (Tropic.spot_intro q7 q39 5 q25 27 rfl rfl) q28 _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q108 q45 (Tropic.Mag.twoMark q7 q42)) _
                      (@Tropic.Mag.weak q7 q39 q42 q72 _ _ (Tropic.spot_intro q7 q39 2 (Slot.t s) 27 rfl rfl) q28 _ (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) (Classical.byContradiction q160) q17 (Tropic.Mag.twoMark q7 q42))) :);
                      have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q78) _ (Tropic.Mag.plus _ _ _ _ q82 _ q199) :); have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _
                      (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) _ _ q83 q1 q13 _ q200 q201 :); have q203 := (Tropic.Mag.joinOut _ _ _ _ q202 (@Tropic.Mag.forceOut q7 q39 q42 q8 q10 _ (Tropic.spot_intro q7 q39 0 q10 27 rfl rfl) q28 _
                      (Tropic.spot_intro q7 q39 9 q28 27 rfl rfl) q79 q13 _ (@Tropic.Mag.plus q7 q39 q42 _ (@Tropic.Mag.ofUnit q7 q39 q42 _ q165) _ (@Tropic.Mag.plus q7 q39 q42 _ q77 _ q80)) (@Tropic.checked q7 q39 _ 27 rfl rfl)) :);
                      have q211 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q203 q205) q210 :); have q218 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q211 q213) q217 :);
                      (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q218 q220) :)
                    exact Classical.byContradiction q222))) le

end Station.Ticket
end OAI.NumberTheory.RankCircuits.Square
