-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Split

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

/-- Per-column price r (`variance` divided by column count).
Small permutation and gate costs; single-column flip costs controlled
by a constant multiple of r. -/
structure Charge (f : File) (X : Vertex → V.Flag) (r : G.R) : Prop where
  coarse : ledgerD ≤ G
  dim : V.dim = 1
  lx : Legal X
  unit (z) : (X z).Within 0 1
  pos : 0 < r
  pays : ¬ ledgerD.Tiny r.val
  var : variance X = G.res cols * r
  rename (q) : cost X (ren q) ≤ r / (G.res cols)^8
  gate (c) : cost X (align (f c)) ≤ r / (G.res cols)^8
  refresh (j b) : cost X (single j b) ≤ 2^80 * r

set_option maxHeartbeats 4000000 in
private theorem bills [Breeze G] (r : G.R) (rp : 0 < r) :
    let p := 100 * (G.res cols * r) / G.res steps
    8*p ≤ r / (G.res cols)^8 ∧
    G.res cols * (4*p) ≤ r / (G.res cols)^8 ∧
    G.res chunks * (200*p) ≤ 2^80 * r := by
  dsimp only
  have u := Breeze.le (G := G)
  refine ⟨by (set_option backward.isDefEq.respectTransparency false in
              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
              have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
              let q4 : (Hy ℝ) := hnatCast cols
              let q5 := Scale.res G q4
              let q6 := 100 * (q5 * r)
              let q7 : (Hy ℝ) := hnatCast steps
              let q8 := q6 / Scale.res G q7
              let q9 := 8 * q8
              let q10 := r / q5 ^ 8
              have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
              let q14 := Tropic.Step.one q13
              let q16 := Scale.R.val (Scale.res G q7)
              let q17 := q7 - q16
              let q19 := q4 ^ 11
              let q20 := Tropic.Step.cost q13 (Scale.v root)
              let q21 := Tropic.Step.cost q13 (hnatCast base)
              let q22 : (Hy ℝ) := hnatCast base ^ 100
              have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              let q24 := Slack 700000000
              let q25 := Scale.R.val q5
              let q26 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 100) (Scale.R.val (q5 * r))
              let q27 := Scale.R.val q6 / q16
              let q28 := q25 ^ 8
              let q29 := Tropic.Op.inv q13 q28
              let q30 := Scale.R.val r / Scale.R.val (q5 ^ 8)
              let q31 := @Tropic.Op.sub q13 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 8) (Scale.R.val q8)) q30
              let q32 := q4 - q25
              let q33 := @Scale.R.val G 0
              let q34 := q33 - Scale.R.val r
              let q35 := Tropic.Step.zero q13
              let q36 := @Tropic.Basis.mk q13 (nat_lit 4451) (@Tropic.fork q13 (nat_lit 15) (Tropic.fork q13 7 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q20) fun h => q14) (Tropic.fork q13 2 (fun h => Scale.v root)
                fun h => q21)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => hnatCast base) fun h => q7) (Tropic.fork q13 6 (fun h => q22) fun h => q4))) (Tropic.fork q13 11 (Tropic.fork q13 9 (Tropic.fork q13 8 (fun h => q19) fun h => 2)
                (Tropic.fork q13 10 (fun h => Tropic.Op.sub q13 2 (Scale.v root)) fun h => Tropic.Step.cost q13 q24)) (Tropic.fork q13 13 (Tropic.fork q13 12 (fun h => q24) fun h => Tropic.Op.sub q13 (hnatCast base) q24) (Tropic.fork q13 14
                (fun h => q17) fun h => q16)))) (@Tropic.fork q13 (nat_lit 23) (Tropic.fork q13 19 (Tropic.fork q13 17 (Tropic.fork q13 16 (fun h => Tropic.Op.sub q13 q7 q19) fun h => q25) (Tropic.fork q13 18 (fun h => Scale.R.val r)
                fun h => q25 * Scale.R.val r)) (Tropic.fork q13 21 (Tropic.fork q13 20 (fun h => Tropic.Op.inv q13 q16) fun h => q26) (Tropic.fork q13 22 (fun h => q27) fun h => q28))) (@Tropic.fork q13 (nat_lit 27) (@Tropic.fork q13
                (nat_lit 25) (Tropic.fork q13 24 (fun h => q29) fun h => q30) (@Tropic.fork q13 (nat_lit 26) (fun (h : ℕ) => @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 8)
                (Scale.R.val q8)) (fun h => q31))) (Tropic.fork q13 29 (Tropic.fork q13 28 (fun h => Tropic.Op.sub q13 q4 q22) fun h => q32) (Tropic.fork q13 30 (fun h => q34) fun h => q35)))))
              have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q36 14 q17 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 15 q16 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 5 q7 4451 rfl rfl) (Tropic.Op.subRow q13 q7 q16)
              have q38 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 16 _ 4451 rfl rfl) q19 _ (@Tropic.spot_intro q13 q36 8 q19 4451 rfl rfl) q7 _ (Tropic.spot_intro q13 q36 5 q7 4451 rfl rfl)
                (@Tropic.Op.subRow q13 q7 q19))
              have q39 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38)
              have q44 := fun (q42 : Tropic.Good q13 false false q24) => @Iff.mp (0 < q24) (¬Tropic.Good q13 true true q24) (Tropic.Op.ltNot q13 q35 q24) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q13 q24 true q42)
              have q45 := Tropic.Step.cmp_link q13 (Scale.v root) q24 q14 (@And.right _ _ (@SlackS_cmp _)) q44
              have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl)
              have q47 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q46) 11
              let q50 := Tropic.Step.two q13
              have q51 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q13 q36 _ _ (@Tropic.spot_intro q13 q36 26 _ 4451 rfl rfl) q27 _ (@Tropic.spot_intro q13 q36 22 q27 4451 rfl rfl) 1 8 (@Tropic.Op.scaleMul q13 _ q27 _ 1 8 rfl
                (@Tropic.Op.castRow q13 8)))
              have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 q31 _ (Tropic.spot_intro q13 q36 27 q31 4451 rfl rfl) q30 _ (@Tropic.spot_intro q13 q36 25 q30 4451 rfl rfl) _ _
                (@Tropic.spot_intro q13 q36 26 _ 4451 rfl rfl) (@Tropic.Op.subRow q13 _ q30)))
              have q57 := fun (q55 : ¬Tropic.Good q13 true false (Scale.R.val r)) => @Iff.mp (q33 < Scale.R.val r) (¬Tropic.Good q13 true true (Scale.R.val r)) (Tropic.Op.ltNot q13 q35 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp)
                (Tropic.Step.sign_cover _ _ q55)
              have q58 := Tropic.Step.prod_sign q13 (Scale.R.val r) q29 q30 (Tropic.Op.divRow q13 (Scale.R.val r) q28) false false (Classical.byContradiction q57) (@Iff.mpr _ _ (@Tropic.Step.inv_good q13 q28 q29 rfl _ _)
                (@Tropic.Step.pow_even q13 q25 q28 4 rfl))
              have q59 := Tropic.Lin.ofGood _ _ _ q31 false _ _ (Tropic.spot_intro q13 q36 25 q30 4451 rfl rfl) q58
              let q68 := Scale.R.val q9
              let q69 := Scale.R.val q10
              have q95 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 28 _ 4451 rfl rfl) q22 _ (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) q4 _
                (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) (@Tropic.Op.subRow q13 q4 q22)))
              have q97 := Tropic.spot_intro q13 q36 28 (Tropic.Op.sub q13 q4 q22) 4451 rfl rfl
              have q98 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q4 q22) cols_cast)
              have q102 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 13 _ 4451 rfl rfl) q24 _ (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) _ _
                (@Tropic.spot_intro q13 q36 4 _ 4451 rfl rfl) (@Tropic.Op.subRow q13 _ q24)))
              have q103 := Tropic.spot_intro q13 q36 4 (hnatCast base) 4451 rfl rfl
              have q104 := Tropic.spot_intro q13 q36 13 (Tropic.Op.sub q13 (hnatCast base) q24) 4451 rfl rfl
              have q105 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 _ q24) base_cast)
              have q108 := fun (q101 : ¬Tropic.Cmp q13 q50 q24 (hnatCast base)) => have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q103 q101)
                (Tropic.Pack.spot (Nat.pow 4451 13)) (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q104 q105) :);
                (Tropic.Lin.finish q13 q36 true q24 true (Tropic.Pack.spot (Nat.pow 4451 12)) (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 4451 13)) (Tropic.Pack.spot (Nat.pow 4451 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 4))) (Tropic.Pack.spot
                   (Nat.pow 4451 13)))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q106) 0 (@Tropic.checked q13 q36 _ 4451 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q35 q24) (@And.left _ _ (@Slack_growth _))) :)
              have q110 := fun (q100 : Tropic.Good q13 true true q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q44 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 _ q22 99 rfl) (@Tropic.Step.sign_zero q13 q22
                (@Tropic.Step.pow_even q13 _ q22 50 rfl) q100))
              have q112 := fun (q94 : ¬Tropic.Cmp q13 q50 q22 q4) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) q94 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 4451 7))) q96 (Tropic.Pack.spot (Nat.pow 4451 28)) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q97 q98) :);
                (Tropic.Lin.finish q13 q36 true q22 true (Tropic.Pack.spot (Nat.pow 4451 6)) (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 4451 28)) (Tropic.Pack.spot (Nat.pow 4451 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 7))) (Tropic.Pack.spot
                   (Nat.pow 4451 28)))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q99) 0 (@Tropic.checked q13 q36 _ 4451 rfl rfl) q110 :)
              have q115 := fun (q113 : Tropic.Good q13 false false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q44 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 _ q22 99 rfl) q113)
              have q116 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q115
              have q117 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 8 q19 4451 rfl rfl) _ rfl q116
              have q118 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q117)
              have q121 := fun (q119 : Tropic.Good q13 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q115 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 q4 q19 10 rfl) q119)
              have q131 := Tropic.Lin.ofZero _ _ false q25 _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 q32 _ (Tropic.spot_intro q13 q36 29 q32 4451 rfl rfl) q25 _ (Tropic.spot_intro q13 q36 17 q25 4451 rfl rfl) q4 _
                (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) (@Tropic.Op.subRow q13 q4 q25)))
              let q133 := Q 509999999
              have q134 := @Iff.mp _ (¬Tropic.Cmp q13 q133 q24 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
              have q135 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q133 _ q46) 200
              have q136 := Tropic.spot_intro q13 q36 18 (Scale.R.val r) 4451 rfl rfl
              have q138 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q13 q36 q26 _ (Tropic.spot_intro q13 q36 21 q26 4451 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 19 _ 4451 rfl rfl) 1 100 (@Tropic.Op.scaleMul q13 _ _ q26 1 100 rfl
                (@Tropic.Op.castRow q13 100)))
              have q162 := fun (q159 : Tropic.Good q13 false false (Scale.R.val r)) => have q160 := (Tropic.Step.of_zero q13 (Scale.R.val r) true q159 :);
                (@Iff.mp (q33 < Scale.R.val r) (¬Tropic.Good q13 true true (Scale.R.val r)) (Tropic.Op.ltNot q13 q35 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp) q160 :)
              have q170 := Tropic.Mag.ofUnit _ _ q133 _ (@Tropic.Mag.negUnit q13 q36 _ (@Tropic.Mag.ofPow q13 q36 _ _ q103 q22 _ (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) 100 rfl (@Tropic.Step.cmp_link q13 q50 q24 _
                (Classical.byContradiction q108) q44)))
              have q173 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q36 q133 _ (@Tropic.Mag.weak q13 q36 q133 q50 q24 _ (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) _ _ q103 (Classical.byContradiction q108) q44
                (@Tropic.Mag.twoMark q13 q133)) 200) _ (@Tropic.Mag.times q13 q36 q133 _ (@Tropic.Mag.weak q13 q36 q133 q50 q22 _ (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) q4 _ (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl)
                (Classical.byContradiction q112) q115 (@Tropic.Mag.twoMark q13 q133)) 2)
              have q174 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q36 q133 _ (@Tropic.Mag.ofUnit q13 q36 q133 _ (Tropic.Mag.negUnit _ _ _ q117)) _ (@Tropic.Mag.times q13 q36 q133 _ (@Tropic.Mag.strong q13 q36 q133 q133 q14 _
                (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) q24 _ (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) q134 q45) 199)) _ q173
              have q201 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q46)
              have q207 := fun (q204 : q33 = Scale.R.val r) => have q205 := (Tropic.Step.of_zero q13 (Scale.R.val r) true (@Iff.mp _ _ (@Tropic.Op.eqZero q13 _) q204) :);
                (@Iff.mp (q33 < Scale.R.val r) (¬Tropic.Good q13 true true (Scale.R.val r)) (Tropic.Op.ltNot q13 q35 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp) q205 :)
              have q208 := Tropic.Op.impApp _ _ (@Scale.R.gap G 0 r) (Iff.mpr (Iff.refl (¬q33 = Scale.R.val r)) q207)
              have q210 := fun (q203 : ¬Tropic.Cmp q13 (Scale.v G) q14 q34) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q34) (Iff.refl (¬Scale.Tiny G q34)) q208 (@Iff.mpr _ _ (@Iff.refl _) q203)
              have q211 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 30 q34 4451 rfl rfl) (Classical.byContradiction q210) q45 (Tropic.Mag.rootMark q13 (Scale.v G))
              have q216 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q35)
              have q217 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q13 q36 31 q35 4451 rfl rfl) q216
              have q221 := Tropic.Lin.ofZero _ _ true (Scale.R.val r) _ (@Tropic.Lin.rzNeg q13 q36 _ (@Tropic.Lin.radd q13 q36 q34 _ (Tropic.spot_intro q13 q36 30 q34 4451 rfl rfl) _ _ q136 q35 _
                (Tropic.spot_intro q13 q36 31 q35 4451 rfl rfl) (@Tropic.Op.subRow q13 q35 _)))
              have q222 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q35)
              have q223 := Tropic.Lin.ofGood _ _ _ (Scale.R.val r) _ _ _ (Tropic.spot_intro q13 q36 31 q35 4451 rfl rfl) q222
              have q227 := fun (q220 : ¬Tropic.Promo q13 false (Scale.R.val r) q34) => have q224 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q36 30 q34 4451 rfl rfl) q220 :); have q225 := (Tropic.Lin.plus _ _ _ _
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 31))) q223 (Tropic.Pack.spot (Nat.pow 4451 30)) q224 :);
                (Tropic.Lin.finish q13 q36 true (Scale.R.val r) true (Tropic.Pack.spot (Nat.pow 4451 18)) q136 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 30)) (Tropic.Pack.spot
                   (Nat.pow 4451 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 31))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 31))) (Tropic.Pack.spot (Nat.pow 4451 30))))
                   (Tropic.Lin.plus _ _ _ _ _ q221 _ q225) 0 (@Tropic.checked q13 q36 _ 4451 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q13 q35 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp)) :)
              have q228 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q227)
              have q230 := fun (q215 : ¬Tropic.Cmp q13 q50 q34 (Scale.R.val r)) => have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 4451 31)) q217 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 18)))
                (Tropic.Lin.ofSmall _ _ true _ true _ _ q136 q215) :); have q219 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q36 _ q34 _ (@Tropic.Lin.radd q13 q36 q34 _
                (Tropic.spot_intro q13 q36 30 q34 4451 rfl rfl) _ _ q136 q35 _ (@Tropic.spot_intro q13 q36 31 q35 4451 rfl rfl) (@Tropic.Op.subRow q13 q35 _))) _ q218 :);
                (Tropic.Lin.finish q13 q36 true q34 false (Tropic.Pack.spot (Nat.pow 4451 30)) (Tropic.spot_intro q13 q36 30 q34 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 30))
                   (Tropic.Pack.spot (Nat.pow 4451 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 31)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 31)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 18))))) q219 0
                   (@Tropic.checked q13 q36 _ 4451 rfl rfl) q228 :)
              have q231 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q210) q45
              have q232 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 30 q34 4451 rfl rfl) _ _ q136 (Classical.byContradiction q230) q231 (Tropic.Mag.twoMark q13 (Scale.v G))
              have q241 := Tropic.spot_intro q13 q36 16 (Tropic.Op.sub q13 q7 q19) 4451 rfl rfl
              have q242 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q7 q19) steps_cast)
              have q245 := Iff.mpr (Tropic.Step.pow_odd q13 q4 q19 5 rfl false) (trop_hnatCast cols)
              have q248 := fun (q244 : Tropic.Good q13 true true q19) => have q246 := (@Iff.mp (Tropic.Good q13 false false q19) (Tropic.Good q13 false false q4) (Tropic.Step.pow_zero_link q13 q4 q19 10 rfl)
                (Tropic.Step.sign_zero _ _ q245 q244) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q115 q246 :)
              have q252 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q13 q36 3 q21 4451 rfl rfl)
              have q255 := Tropic.Mag.ofUnit _ _ q133 _ (Tropic.Mag.negUnit _ _ _ q46)
              have q260 := Tropic.Mag.ofUnit _ _ q133 _ q46
              have q262 := fun (q254 : Tropic.Cmp q13 q50 (Tropic.Step.cost q13 q24) q14) => have q256 := (Tropic.Mag.plus _ _ _ _ q255 _ (@Tropic.Mag.weak q13 q36 q133 q50 _ _ (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) q14 _
                (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) q254 (@Tropic.Step.cmp_link q13 q50 q24 _ (@Tropic.Step.cost_lb q13 q24) q44) (Tropic.Mag.twoMark q13 q133)) :); have q257 := (Tropic.Mag.forceMark _ _ _ _ _
                (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) _ q256 (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); have q258 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) q257 :);
                have q259 := (Tropic.Mag.plus _ _ _ _ q258 _ (@Tropic.Mag.weak q13 q36 q133 q50 q24 _ (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) (@Tropic.Step.cost_lb q13 q24) q44
                (Tropic.Mag.twoMark q13 q133)) :); have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) q134 q45 _
                (Tropic.Mag.plus _ _ _ _ q260 _ q259) (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q261 :)
              have q263 := Tropic.Mag.ofUnit _ _ q50 _ (Tropic.Mag.negUnit _ _ _ q46)
              have q266 := fun (q264 : Tropic.Good q13 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q264)
              have q276 := fun (q253 : Tropic.Cmp q13 q50 q21 q14) => have q267 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 3 q21 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) q253 q266
                (Tropic.Mag.rootMark q13 q50) :); have q268 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q36 3 q21 4451 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q263 _ q267) (@Tropic.checked q13 q36 _ 4451 rfl rfl) :);
                have q269 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q13 q36 3 q21 4451 rfl rfl) q268 :); have q270 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 q36 q50 q50 _ _
                (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) q24 _ (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) (@Tropic.Step.cost_ub q13 q24 q262) (@Tropic.Step.cmp_link q13 q50 q24 _ (@Tropic.Step.cost_lb q13 q24) q44)
                (@Tropic.Mag.rootMark q13 q50)) _ q269 :); have q271 := (Tropic.Mag.plus _ _ _ _ q270 _ (@Tropic.Mag.plus q13 q36 q50 _ (@Tropic.Mag.weak q13 q36 q50 q50 _ _ q103 q21 _ (Tropic.spot_intro q13 q36 3 q21 4451 rfl rfl)
                (@Tropic.Step.cost_lb q13 _) (@Tropic.Step.cmp_link q13 q50 q24 _ (Classical.byContradiction q108) q44) (Tropic.Mag.rootMark q13 q50)) _ (@Tropic.Mag.weak q13 q36 q50 q50 q24 _
                (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) _ _ q103 (Classical.byContradiction q108) q44 (Tropic.Mag.rootMark q13 q50))) :); have q272 := (Tropic.Mag.forceMark _ _ _ _ _
                (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) _ q271 (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); have q273 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) q272 :);
                have q274 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q50 _ q46) _ q273 :); have q275 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) _ _
                (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) q262 q45 _ q274 (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q275 :)
              have q277 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q36 3 q21 4451 rfl rfl) _ _ q103 (Tropic.Step.cost_ub _ _ q276) q266 (Tropic.Mag.twoMark q13 (Scale.v G))
              have q278 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q252 1100) _ (Tropic.Mag.times _ _ _ _ q277 1100)
              have q279 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q13 q36 _ (@Tropic.Mag.ofPow q13 q36 _ _ q103 q22 _ (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) 100 rfl (@Tropic.Step.cmp_link q13 q50 q24 _
                (Classical.byContradiction q108) q44)))
              have q280 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q279 11) _ q118
              have q287 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q108) q44
              have q288 := Tropic.spot_intro q13 q36 2 (Scale.v root) 4451 rfl rfl
              have q290 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q13 q36 _ (@Tropic.Lin.rscale q13 q36 _ _ (@Tropic.spot_intro q13 q36 9 _ 4451 rfl rfl) q14 _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) 1 2
                (@Tropic.Op.castRow q13 2)) _ (@Tropic.Lin.radd q13 q36 _ _ (@Tropic.spot_intro q13 q36 10 _ 4451 rfl rfl) _ _ q288 _ _ (@Tropic.spot_intro q13 q36 9 _ 4451 rfl rfl) (@Tropic.Op.subRow q13 _ _)))
              have q291 := Tropic.spot_intro q13 q36 10 (Tropic.Op.sub q13 2 (Scale.v root)) 4451 rfl rfl
              have q292 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 2 (Scale.v root))) (Tropic.Op.leSub q13 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
              have q295 := fun (q289 : ¬Tropic.Promo q13 true q14 (Scale.v root)) => have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q288 q289)
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 10))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q291 q292) :);
                (Tropic.Lin.finish q13 q36 true q14 true (Tropic.Pack.spot (Nat.pow 4451 1)) (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                   (Nat.pow 4451 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 10)) (Tropic.Pack.spot (Nat.pow 4451 2)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 10)))))
                   (Tropic.Lin.plus _ _ _ _ _ q290 _ q293) 1 (@Tropic.checked q13 q36 _ 4451 rfl rfl) (Tropic.Step.pos_one q13) :)
              have q296 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q295)
              have q297 := Tropic.Mag.weak _ _ _ _ _ _ q288 _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) u (Tropic.Step.cmp_link _ q50 _ _ q296 q45) (Tropic.Mag.rootMark q13 (Scale.v G))
              have q301 := fun (q299 : Tropic.Good q13 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q299)
              have q310 := fun (q298 : Tropic.Cmp q13 q50 q20 q14) => have q302 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q20 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) q298 q301
                (Tropic.Mag.rootMark q13 q50) :); have q303 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q20 4451 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q263 _ q302) (@Tropic.checked q13 q36 _ 4451 rfl rfl) :);
                have q304 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q44 q303 :); have q305 := (Tropic.Mag.plus _ _ _ _
                (@Tropic.Mag.weak q13 q36 q50 q50 _ _ (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) q24 _ (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) (@Tropic.Step.cost_ub q13 q24 q262) (@Tropic.Step.cmp_link q13 q50 q24 _
                (@Tropic.Step.cost_lb q13 q24) q44) (Tropic.Mag.rootMark q13 q50)) _ q304 :); have q306 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q263 _ q305)
                (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); have q307 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) q306 :); have q308 := (Tropic.Mag.plus _ _ _ _
                (Tropic.Mag.ofUnit _ _ q50 _ q46) _ q307 :); have q309 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 11 _ 4451 rfl rfl) q262 q45 _ q308
                (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q309 :)
              have q311 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q36 0 q20 4451 rfl rfl) _ _ q288 (Tropic.Step.cost_ub _ _ q310) q301 (Tropic.Mag.twoMark q13 (Scale.v G))
              have q312 := Tropic.Mag.plus _ _ _ _ q201 _ (Tropic.Mag.plus _ _ _ _ q297 _ q311)
              have q313 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q36 0 q20 4451 rfl rfl) _ q312 (@Tropic.checked q13 q36 _ 4451 rfl rfl)
              have q314 := Tropic.Mag.weak _ _ _ _ _ _ q103 _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) (@And.right _ _ root_cmp) q287 q313
              have q315 := Tropic.Mag.plus _ _ _ _ q201 _ (Tropic.Mag.plus _ _ _ _ q277 _ q314)
              have q316 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q36 3 q21 4451 rfl rfl) _ q315 (@Tropic.checked q13 q36 _ 4451 rfl rfl)
              have q317 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q13 q36 3 q21 4451 rfl rfl) q316
              have q318 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q317 1100) _ (@Tropic.Mag.times q13 q36 _ _ (@Tropic.Mag.weak q13 q36 _ q50 _ _ q103 q21 _ (Tropic.spot_intro q13 q36 3 q21 4451 rfl rfl)
                (@Tropic.Step.cost_lb q13 _) q287 (Tropic.Mag.twoMark q13 (Scale.v G))) 1100)
              have q319 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q46
              have q320 := Tropic.Mag.ofPow _ _ _ _ q103 _ _ (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) _ rfl q287
              have q321 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q320) 11
              have q322 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q117
              have q325 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q7 q19) steps_cast)
              have q333 := Tropic.checked q13 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 16)) (Tropic.Pack.spot (Nat.pow 4451 8))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 4451 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5))) (Tropic.Pack.spot (Nat.pow 4451 16)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 4451 8))) 1))) 4451 rfl rfl
              have q335 := fun (q329 : ¬Tropic.Cmp q13 q50 q19 q7) => have q330 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q36 5 q7 4451 rfl rfl) q329 :); have q331 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 4451 5))) q330 (Tropic.Pack.spot (Nat.pow 4451 16)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q241 q242) :); have q332 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q36 _ q19 _ q38) _ q331 :);
                (Tropic.Lin.finish q13 q36 true q19 true (Tropic.Pack.spot (Nat.pow 4451 8)) (Tropic.spot_intro q13 q36 8 q19 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 4451 16)) (Tropic.Pack.spot (Nat.pow 4451 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5))) (Tropic.Pack.spot
                   (Nat.pow 4451 16)))) q332 0 q333 q248 :)
              have q338 := fun (q328 : Tropic.Good q13 true true q7) => have q336 := (Tropic.Step.sign_zero q13 q7 (trop_hnatCast steps) q328 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q335) q121 q336 :)
              have q340 := fun (q323 : ¬Tropic.Cmp q13 q50 q7 q19) => have q324 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q36 8 q19 4451 rfl rfl) q323 :); have q326 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 4451 8))) q324 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 16))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q241 q325) :); have q327 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q36 _ q7 _
                (@Tropic.Lin.radd q13 q36 _ _ q241 q19 _ (Tropic.spot_intro q13 q36 8 q19 4451 rfl rfl) q7 _ (Tropic.spot_intro q13 q36 5 q7 4451 rfl rfl) (@Tropic.Op.subRow q13 q7 q19))) _ q326 :);
                (Tropic.Lin.finish q13 q36 true q7 true (Tropic.Pack.spot (Nat.pow 4451 5)) (Tropic.spot_intro q13 q36 5 q7 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 16))
                   (Tropic.Pack.spot (Nat.pow 4451 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 4451 16))))) q327 0 (@Tropic.checked q13 q36 _ 4451 rfl rfl) q338 :)
              have q341 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q335) q121
              have q342 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 5 q7 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 8 q19 4451 rfl rfl) (Classical.byContradiction q340) q341 (Tropic.Mag.twoMark q13 (Scale.v G))
              have q345 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q4 q22) cols_cast)
              have q352 := fun (q348 : Tropic.Good q13 true true q4) => have q349 := (Iff.mpr (Tropic.Step.pow_odd q13 q4 q19 5 rfl true) q348 :); have q350 := (@Iff.mp (Tropic.Good q13 false false q19) (Tropic.Good q13 false false q4)
                (Tropic.Step.pow_zero_link q13 q4 q19 10 rfl) (Tropic.Step.sign_zero _ _ q245 q349) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q115 q350 :)
              have q354 := fun (q343 : ¬Tropic.Cmp q13 q50 q4 q22) => have q344 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) q343 :); have q346 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 4451 6))) q344 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 28))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q97 q345) :); have q347 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q36 _ q4 _
                (@Tropic.Lin.radd q13 q36 _ _ q97 q22 _ (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) q4 _ (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) (@Tropic.Op.subRow q13 q4 q22))) _ q346 :);
                (Tropic.Lin.finish q13 q36 true q4 true (Tropic.Pack.spot (Nat.pow 4451 7)) (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 28))
                   (Tropic.Pack.spot (Nat.pow 4451 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 4451 28))))) q347 0 (@Tropic.checked q13 q36 _ 4451 rfl rfl) q352 :)
              have q355 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) (Classical.byContradiction q354) q116 (Tropic.Mag.twoMark q13 (Scale.v G))
              have q356 := Tropic.Mag.plus _ _ _ _ q342 _ (Tropic.Mag.times _ _ _ _ q355 11)
              have q357 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q321 _ q322) _ q356
              have q358 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q319 _ q318) _ q357
              have q360 := fun (q1 : ¬q9 ≤ q10) => have q64 := (fun (q62 : Tropic.Good q13 true true q31) => q1 (@Iff.mpr _ _ (@RTrop.le G q9 q10) (@Iff.mpr _ _ (@Tropic.Op.leSub q13 _ q30) q62)) :); have q66 := (fun
                (q49 : ¬Tropic.Cmp q13 q50 q31 q27) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q36 22 q27 4451 rfl rfl) q49 :); have q54 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 4451 22))) q53 8 :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q54 (Tropic.Pack.spot (Nat.pow 4451 25)) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q52) _ q60 :);
                (Tropic.Lin.finish q13 q36 true q31 true (Tropic.Pack.spot (Nat.pow 4451 27)) (Tropic.spot_intro q13 q36 27 q31 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                (Tropic.Pack.spot (Nat.pow 4451 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 22)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 27))
                (Tropic.Pack.spot (Nat.pow 4451 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 26)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 22))) 8) (Tropic.Pack.spot
                (Nat.pow 4451 25)))) q61 0 (@Tropic.checked q13 q36 _ 4451 rfl rfl) q64 :) :); have q71 := (fun (q67 : Tropic.Good q13 false false q31) => have q70 := (@Iff.mpr (q68 ≤ q69) (Tropic.Good q13 true true q31)
                (@Tropic.Op.leSub q13 _ q30) (Tropic.Step.of_zero _ _ true q67) :); (q1 (Iff.mpr (@RTrop.le G q9 q10) q70) :) :); have q75 := (fun (q48 : Tropic.Good q13 false false q16) => have q72 := (Iff.mpr
                (@Tropic.Step.inv_good q13 q16 _ rfl _ _) q48 :); have q73 := (Tropic.Step.prod_right _ q26 _ q27 (Tropic.Op.divRow q13 q26 q16) q72 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q71 q73 :) :);
                have q76 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q13 q36 15 q16 4451 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 20 _ 4451 rfl rfl) rfl q75 :); have q77 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
                (Tropic.Mag.negUnit _ _ _ q76) :); have q82 := (fun (q79 : q68 = q69) => have q80 := (@Iff.mp (q68 = q69) (Tropic.Good q13 false false q31) (@Tropic.Op.eqSub q13 _ q30) q79 :); have q81 := (@Iff.mpr (q68 ≤ q69)
                (Tropic.Good q13 true true q31) (@Tropic.Op.leSub q13 _ q30) (Tropic.Step.of_zero _ _ true q80) :); (q1 (Iff.mpr (@RTrop.le G q9 q10) q81) :) :); have q83 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q9 q10) (Iff.mpr
                (@Iff.refl _) q82) :); have q85 := (fun (q78 : ¬Tropic.Cmp q13 (Scale.v G) q14 q31) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q68 - q69)) (@Iff.refl _) q83 (@Iff.mpr _ _ (@Iff.refl _) q78) :);
                have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 27 q31 4451 rfl rfl) (Classical.byContradiction q85) q45 (Tropic.Mag.rootMark q13 (Scale.v G)) :);
                have q87 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q36 _ _ (@Tropic.Mag.ofMul q13 q36 q26 _ (@Tropic.spot_intro q13 q36 21 q26 4451 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 20 _ 4451 rfl rfl) q27 _
                (Tropic.spot_intro q13 q36 22 q27 4451 rfl rfl) (Tropic.Op.divRow q13 q26 q16) (@Tropic.Step.cmp_link q13 q50 q31 q27 (Classical.byContradiction q66) q71))) _ q86 :); have q88 := (Tropic.Mag.plus _ _ _ _
                (Tropic.Mag.plus _ _ _ _ q47 _ q77) _ q87 :); have q91 := (fun (q89 : Tropic.Good q13 false false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q71 (@Tropic.Step.prod_left q13 q26 _ q27
                (Tropic.Op.divRow q13 q26 q16) q89) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 21 q26 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) (@Scale.R.mod G q6) q91
                (Tropic.Mag.rootMark q13 (Scale.v G)) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 27 q31 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 22 q27 4451 rfl rfl) (Classical.byContradiction q66) q71
                (Tropic.Mag.twoMark q13 (Scale.v G)) :); have q143 := (fun (q137 : ¬Tropic.Cmp q13 q50 q26 (q25 * Scale.R.val r)) => have q139 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                (@Tropic.spot_intro q13 q36 19 _ 4451 rfl rfl) q137 :); have q140 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 19))) q139 100 :); have q141 := (Tropic.Lin.plus _ _ _ _ _
                (Tropic.Lin.ofZero _ _ false q26 _ q138) _ q140 :); (Tropic.Lin.finish q13 q36 false q26 true (Tropic.Pack.spot (Nat.pow 4451 21)) (Tropic.spot_intro q13 q36 21 q26 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 19)) 100)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 4451 19))) 100)) q141 0 (@Tropic.checked q13 q36 _ 4451 rfl rfl) q91 :) :); have q144 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q143) q91 :); have q145 := (Tropic.Mag.ofMul _ _ _ _
                (Tropic.spot_intro q13 q36 17 q25 4451 rfl rfl) _ _ q136 _ _ (@Tropic.spot_intro q13 q36 19 _ 4451 rfl rfl) rfl q144 :); have q146 := (Tropic.Mag.ofUnit _ _ q133 _ q145 :); have q147 := (Tropic.Mag.plus _ _ _ _
                (@Tropic.Mag.ofUnit q13 q36 q133 _ (Tropic.Mag.negUnit _ _ _ q76)) _ (@Tropic.Mag.ofUnit q13 q36 q133 _ (@Tropic.Mag.ofMul q13 q36 q26 _ (Tropic.spot_intro q13 q36 21 q26 4451 rfl rfl) _ _
                (@Tropic.spot_intro q13 q36 20 _ 4451 rfl rfl) q27 _ (Tropic.spot_intro q13 q36 22 q27 4451 rfl rfl) (Tropic.Op.divRow q13 q26 q16) (@Tropic.Step.cmp_link q13 q50 q31 q27 (Classical.byContradiction q66) q71))) :);
                have q148 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q135 _ q146) _ q147 :); have q151 := (fun (q149 : Tropic.Good q13 false false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q143) q91
                (@Tropic.Step.prod_left q13 q25 _ _ rfl q149) :); have q152 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q13 q36 17 q25 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 23 q28 4451 rfl rfl) _ rfl q151 :); have q155 := (fun
                (q153 : Tropic.Good q13 false false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q143) q91 (@Tropic.Step.prod_left q13 q25 _ _ rfl (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q13 q25 q28 7 rfl) q153)) :);
                have q156 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q13 q36 23 q28 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 24 q29 4451 rfl rfl) rfl q155 :); have q157 := (Tropic.Mag.ofUnit _ _ q133 _ q152 :);
                have q158 := (Tropic.Mag.ofUnit _ _ q133 _ q156 :); have q166 := (fun (q163 : Tropic.Good q13 false false q29) => have q164 := (Tropic.Step.prod_left q13 q25 (Scale.R.val r) (q25 * Scale.R.val r) rfl (@Iff.mp _ _
                (@Tropic.Step.pow_zero_link q13 q25 q28 7 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q28 q29 rfl _ _) q163)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q143) q91 q164 :) :);
                have q167 := (Tropic.Step.prod_nz q13 (Scale.R.val r) q29 q30 (Tropic.Op.divRow q13 (Scale.R.val r) q28) q162 q166 :); have q168 := (Tropic.Mag.ofMul _ _ _ _ q136 _ _ (Tropic.spot_intro q13 q36 24 q29 4451 rfl rfl) _ _
                (Tropic.spot_intro q13 q36 25 q30 4451 rfl rfl) (Tropic.Op.divRow q13 (Scale.R.val r) q28) q167 :); have q169 := (Tropic.Mag.ofUnit _ _ q133 _ (Tropic.Mag.negUnit _ _ _ q168) :); have q171 := (Tropic.Mag.plus _ _ _ _ q169 _
                (Tropic.Mag.times _ _ _ _ q170 2) :); have q172 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q157 _ q158) _ q171 :); have q181 := (fun (q179 : ¬Tropic.Good q13 true false q31) => q1 (@Iff.mpr _ _ (@RTrop.le G q9 q10)
                (@Iff.mpr _ _ (@Tropic.Op.leSub q13 _ q30) (@Tropic.Step.sign_cover q13 q31 q179))) :); have q182 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q13 q36 27 q31 4451 rfl rfl) (Classical.byContradiction q181) :);
                have q187 := (fun (q185 : Tropic.Good q13 true true q30) => Tropic.Step.prod_nz q13 (Scale.R.val r) q29 q30 (Tropic.Op.divRow q13 (Scale.R.val r) q28) q162 q166 (Tropic.Step.sign_zero _ _ q58 q185) :); have q189 := (fun
                (q176 : ¬Tropic.Cmp q13 q50 q30 q27) => have q177 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q13 q36 22 q27 4451 rfl rfl) q176 :); have q178 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 4451 22))) q177 8 :); have q183 := (Tropic.Lin.plus _ _ _ _ _ q178 (Tropic.Pack.spot (Nat.pow 4451 27)) q182 :); have q184 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q13 q36 _ q30 _ q52) _ q183 :);
                (Tropic.Lin.finish q13 q36 true q30 true (Tropic.Pack.spot (Nat.pow 4451 25)) (Tropic.spot_intro q13 q36 25 q30 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                (Tropic.Pack.spot (Nat.pow 4451 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 22)) 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 27))
                (Tropic.Pack.spot (Nat.pow 4451 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 26)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 22))) 8) (Tropic.Pack.spot
                (Nat.pow 4451 27)))) q184 0 (@Tropic.checked q13 q36 _ 4451 rfl rfl) q187 :) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 25 q30 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 22 q27 4451 rfl rfl)
                (Classical.byContradiction q189) q167 (Tropic.Mag.twoMark q13 q133) :); have q202 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q201 8) _ (@Tropic.Mag.ofUnit q13 q36 _ _ q152) :);
                have q212 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q36 _ _ (Tropic.Mag.negUnit _ _ _ q168)) _ q211 :); have q213 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q36 _ _ q156) _ q212 :);
                have q214 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q36 25 q30 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 22 q27 4451 rfl rfl) (Classical.byContradiction q189) q167 (Tropic.Mag.twoMark q13 (Scale.v G)) :);
                have q237 := (fun (q40 : Tropic.Promo q13 true q19 q16) => have q122 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q36 8 q19 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 15 q16 4451 rfl rfl)
                (Tropic.Step.promo_cmp _ _ _ _ q40) q121 (Tropic.Mag.twoMark q13 (Scale.v G)) :); have q124 := (Tropic.Mag.plus _ _ _ _ q118 _ (Tropic.Mag.plus _ _ _ _ q122 _ q123) :); have q127 := (fun (q41 : ¬Tropic.Cmp q13
                (Scale.v G) q4 q14) => have q93 := (Tropic.Mag.plus _ _ _ _ q92 _ (@Tropic.Mag.times q13 q36 _ _ (@Tropic.Mag.strong q13 q36 _ _ q14 _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) q4 _
                (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) q41 q45) 10) :); have q125 := (Tropic.Mag.plus _ _ _ _ q88 _ (Tropic.Mag.plus _ _ _ _ q93 _ q124) :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) q41 q45 _ q125 (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q126 :) :);
                have q128 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q127) :); have q129 := (@Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q14 q32) (@Iff.refl _) q128 :);
                have q175 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q36 8 q19 4451 rfl rfl) _ _ (Tropic.spot_intro q13 q36 15 q16 4451 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q40) q121 (Tropic.Mag.twoMark q13 q133) :);
                have q194 := (fun (q132 : Tropic.Cmp q13 q50 q25 q4) => have q191 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q175 _ q190) _ (@Tropic.Mag.plus q13 q36 q133 _ (@Tropic.Mag.times q13 q36 q133 _
                (@Tropic.Mag.weak q13 q36 q133 q50 q25 _ (Tropic.spot_intro q13 q36 17 q25 4451 rfl rfl) q4 _ (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) q132 q151 (Tropic.Mag.twoMark q13 q133)) 9) _
                (@Tropic.Mag.weak q13 q36 q133 q50 q26 _ (Tropic.spot_intro q13 q36 21 q26 4451 rfl rfl) _ _ (@Tropic.spot_intro q13 q36 19 _ 4451 rfl rfl) (Classical.byContradiction q143) q91 (Tropic.Mag.twoMark q13 q133))) :);
                have q192 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q148 _ q172) _ (Tropic.Mag.plus _ _ _ _ q174 _ q191) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) _ _
                (Tropic.spot_intro q13 q36 12 q24 4451 rfl rfl) q134 q45 _ q192 (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q193 :) :); have q195 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl) q194 :); have q199 := (fun (q130 : ¬Tropic.Cmp q13 q50 q25 q32) => have q196 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q36 29 q32 4451 rfl rfl) q130 :);
                have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 7))) q195 (Tropic.Pack.spot (Nat.pow 4451 29)) q196 :); (Tropic.Lin.finish q13 q36 false q25 true (Tropic.Pack.spot (Nat.pow 4451 17))
                (Tropic.spot_intro q13 q36 17 q25 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 29)) (Tropic.Pack.spot (Nat.pow 4451 17))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 4451 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 7))) (Tropic.Pack.spot (Nat.pow 4451 29)))) (Tropic.Lin.plus _ _ _ _ _ q131 _ q197) 0
                (@Tropic.checked q13 q36 _ 4451 rfl rfl) q151 :) :); have q200 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q199) q151 :); have q233 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 q36 _ _
                (@Tropic.Mag.weak q13 q36 _ q50 q25 _ (Tropic.spot_intro q13 q36 17 q25 4451 rfl rfl) q32 _ (Tropic.spot_intro q13 q36 29 q32 4451 rfl rfl) (Classical.byContradiction q199) q151 (Tropic.Mag.twoMark q13
                (Scale.v G))) 8) _ q232 :); have q234 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 q36 _ _ (@Tropic.Mag.weak q13 q36 _ _ q27 _ (Tropic.spot_intro q13 q36 22 q27 4451 rfl rfl) q14 _
                (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) (@Scale.R.mod G q8) (@Tropic.Step.cmp_link q13 q50 q31 q27 (Classical.byContradiction q66) q71) (Tropic.Mag.rootMark q13 (Scale.v G))) _ (@Tropic.Mag.times q13 q36 _ _
                (@Tropic.Mag.strong q13 q36 _ _ q32 _ (Tropic.spot_intro q13 q36 29 q32 4451 rfl rfl) q14 _ (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) q129 q200) 7)) _ (Tropic.Mag.plus _ _ _ _ q214 _ q233) :);
                have q235 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q202 _ q213) _ q234 :); have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q36 29 q32 4451 rfl rfl) _ _
                (Tropic.spot_intro q13 q36 1 q14 4451 rfl rfl) q129 q200 _ q235 (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q236 :) :); have q238 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                (Tropic.spot_intro q13 q36 15 q16 4451 rfl rfl) q237 :); have q239 := (Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 15))) q238 :); have q250 := (fun
                (q18 : ¬Tropic.Promo q13 true q19 q17) => have q240 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q13 q36 14 q17 4451 rfl rfl) q18 :); have q243 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 4451 14))) q240 (Tropic.Pack.spot (Nat.pow 4451 16)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q241 q242) :); (Tropic.Lin.finish q13 q36 true q19 true (Tropic.Pack.spot (Nat.pow 4451 8))
                (@Tropic.spot_intro q13 _ 8 q19 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 14)) (Tropic.Pack.spot (Nat.pow 4451 15)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 16)) (Tropic.Pack.spot (Nat.pow 4451 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 4451 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 14))) (Tropic.Pack.spot (Nat.pow 4451 16))))
                (Tropic.Lin.plus _ _ _ _ _ q239 _ q243) 0 (@Tropic.checked q13 q36 _ 4451 rfl rfl) q248 :) :); have q251 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q250) :); have q281 := (Tropic.Mag.plus _ _ _ _ q280 _
                (@Tropic.Mag.plus q13 q36 _ _ (@Tropic.Mag.times q13 q36 _ _ (@Tropic.Mag.weak q13 q36 _ q50 q22 _ (Tropic.spot_intro q13 q36 6 q22 4451 rfl rfl) q4 _ (Tropic.spot_intro q13 q36 7 q4 4451 rfl rfl)
                (Classical.byContradiction q112) q115 (Tropic.Mag.twoMark q13 (Scale.v G))) 11) _ (@Tropic.Mag.weak q13 q36 _ q50 q19 _ (Tropic.spot_intro q13 q36 8 q19 4451 rfl rfl) q17 _
                (Tropic.spot_intro q13 q36 14 q17 4451 rfl rfl) q251 q121 (Tropic.Mag.twoMark q13 (Scale.v G)))) :); have q282 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q201 _ q278) _ q281 :); have q284 := (fun
                (q15 : ¬Tropic.Cmp q13 (Scale.v G) q14 q17) => have q283 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 14 q17 4451 rfl rfl) _ _ (@Tropic.spot_intro q13 _ 1 q14 4451 rfl rfl) q15
                (Tropic.Step.cmp_link _ q50 _ _ q251 q121) _ q282 (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q283 :) :); have q286 := (fun (q11 : Tropic.Cmp q13 (Scale.v G) q7 q14) => @Iff.mp _ (¬Tropic.Cmp q13
                (Scale.v G) q14 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q7) q11) (Classical.byContradiction q284) :); have q359 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 4451 rfl rfl) _ _
                (@Tropic.spot_intro _ _ 5 q7 4451 rfl rfl) q286 q45 _ q358 (@Tropic.checked q13 q36 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q359 :)
              exact Classical.byContradiction q360), by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 : (Hy ℝ) := hnatCast cols
                                                         let q3 := Scale.res G q2
                                                         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                         have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                         let q6 := 100 * (q3 * r)
                                                         let q7 : (Hy ℝ) := hnatCast steps
                                                         let q8 := q6 / Scale.res G q7
                                                         let q9 := 4 * q8
                                                         let q10 := q3 * q9
                                                         let q11 := r / q3 ^ 8
                                                         have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
                                                         let q15 := Tropic.Step.one q14
                                                         let q17 := Slack 700000000
                                                         let q18 := Tropic.Step.zero q14
                                                         have q20 := fun (q16 : Tropic.Good q14 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q14 true true q17) (Tropic.Op.ltNot q14 q18 q17) (@And.left _ _ (@Slack_growth _))
                                                           (Tropic.Step.of_zero q14 q17 true q16)
                                                         have q21 := Tropic.Step.cmp_link q14 (Scale.v root) q17 q15 (@And.right _ _ (@SlackS_cmp _)) q20
                                                         let q22 := Scale.R.val (Scale.res G q7)
                                                         let q23 := q7 - q22
                                                         let q24 := Tropic.Step.cost q14 (hnatCast base)
                                                         let q25 : (Hy ℝ) := hnatCast base ^ 100
                                                         let q26 := q2 ^ 11
                                                         let q27 := Tropic.Step.cost q14 (Scale.v root)
                                                         have q28 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         let q29 := Scale.R.val q3
                                                         let q30 := q29 * Scale.R.val r
                                                         let q31 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 100) (Scale.R.val (q3 * r))
                                                         let q32 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 4) (Scale.R.val q8)
                                                         let q33 := q29 * Scale.R.val q9
                                                         let q34 := q29 ^ 8
                                                         let q35 := Tropic.Op.inv q14 q34
                                                         let q36 := Scale.R.val r / Scale.R.val (q3 ^ 8)
                                                         let q37 := Tropic.Op.sub q14 q33 q36
                                                         let q38 := q2 - q29
                                                         let q39 : (Tropic.Basis q14) := { base := 4451, env := Tropic.fork q14 14 (Tropic.fork q14 6 (Tropic.fork q14 2 (Tropic.fork q14 0 (fun h => q23) (Tropic.fork q14 1 (fun h => q15)
                                                                                             fun h => q24)) (Tropic.fork q14 4 (Tropic.fork q14 3 (fun h => hnatCast base) fun h => q25) (Tropic.fork q14 5 (fun h => q2) fun h => q26)))
                                                                                             (Tropic.fork q14 10 (Tropic.fork q14 8 (Tropic.fork q14 7 (fun h => Tropic.Op.sub q14 q7 q26) fun h => q7) (Tropic.fork q14 9 (fun h =>
                                                                                             Tropic.Op.sub q14 q2 q25) fun h => Tropic.Op.sub q14 (hnatCast base) q17)) (Tropic.fork q14 12 (Tropic.fork q14 11 (fun h => q17) fun h => q27)
                                                                                             (Tropic.fork q14 13 (fun h => Scale.v root) fun h => 2)))) (Tropic.fork q14 22 (Tropic.fork q14 18 (Tropic.fork q14 16 (Tropic.fork q14 15
                                                           (fun h => Tropic.Op.sub q14 2 (Scale.v root)) fun h => Tropic.Step.cost q14 q17) (Tropic.fork q14 17 (fun h => q22) fun h => q29)) (Tropic.fork q14 20 (Tropic.fork q14 19 (fun h =>
                                                           Scale.R.val r) fun h => q30) (Tropic.fork q14 21 (fun h => Tropic.Op.inv q14 q22) fun h => q31))) (Tropic.fork q14 26 (Tropic.fork q14 24 (Tropic.fork q14 23 (fun h =>
                                                           Scale.R.val q6 / q22) fun h => q32) (Tropic.fork q14 25 (fun h => q33) fun h => q34)) (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q35) fun h => q36) (Tropic.fork q14 29
                                                           (fun h => q37) fun h => q38)))) }
                                                         have q40 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl)
                                                         have q41 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q40)
                                                         have q43 := Tropic.spot_intro q14 q39 3 (hnatCast base) 4451 rfl rfl
                                                         let q45 := Tropic.Step.two q14
                                                         let q47 := Q 509999999
                                                         have q48 := @Iff.mp _ (¬Tropic.Cmp q14 q47 q17 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                         have q49 := Tropic.Mag.ofUnit _ _ q47 _ (Tropic.Mag.negUnit _ _ _ q40)
                                                         have q54 := Tropic.Mag.ofUnit _ _ q47 _ q40
                                                         have q56 := fun (q46 : Tropic.Cmp q14 q45 (Tropic.Step.cost q14 q17) q15) => have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q14 q39 q47 q45 _ _
                                                           (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) q15 _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) q46 (@Tropic.Step.cmp_link q14 q45 q17 _ (@Tropic.Step.cost_lb q14 q17) q20)
                                                           (@Tropic.Mag.twoMark q14 q47)) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) _ q50 (@Tropic.checked q14 q39 _ 4451 rfl rfl) :);
                                                           have q52 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) q51 :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q14 q39 q47 q45 q17 _
                                                           (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) _ _ (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) (@Tropic.Step.cost_lb q14 q17) q20 (@Tropic.Mag.twoMark q14 q47)) :);
                                                           have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) q48 q21 _
                                                           (Tropic.Mag.plus _ _ _ _ q54 _ q53) (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :)
                                                         have q57 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q40)
                                                         have q60 := fun (q58 : Tropic.Good q14 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q58)
                                                         have q66 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q14 q39 _ (@Tropic.Lin.radd q14 q39 _ _ (@Tropic.spot_intro q14 q39 10 _ 4451 rfl rfl) q17 _
                                                           (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) _ _ q43 (@Tropic.Op.subRow q14 _ q17)))
                                                         have q67 := Tropic.spot_intro q14 q39 10 (Tropic.Op.sub q14 (hnatCast base) q17) 4451 rfl rfl
                                                         have q68 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 _ q17) base_cast)
                                                         have q71 := fun (q65 : ¬Tropic.Cmp q14 q45 q17 (hnatCast base)) => have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 3)))
                                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q43 q65) (Tropic.Pack.spot (Nat.pow 4451 10)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q67 q68) :);
                                                           (Tropic.Lin.finish q14 q39 true q17 true (Tropic.Pack.spot (Nat.pow 4451 11)) (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 10)) (Tropic.Pack.spot (Nat.pow 4451 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 3))))) (Tropic.Pack.plus
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 3))) (Tropic.Pack.spot (Nat.pow 4451 10)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q69) 0 (@Tropic.checked q14 q39 _ 4451 rfl rfl)
                                                              (@Iff.mp _ _ (Tropic.Op.ltNot q14 q18 q17) (@And.left _ _ (@Slack_growth _))) :)
                                                         have q72 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q20
                                                         have q73 := Tropic.Mag.weak _ _ _ q45 _ _ q43 _ _ (Tropic.spot_intro q14 q39 2 q24 4451 rfl rfl) (Tropic.Step.cost_lb q14 (hnatCast base)) q72 (Tropic.Mag.rootMark q14 q45)
                                                         have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) _ _ q43 (Classical.byContradiction q71) q20 (Tropic.Mag.rootMark q14 q45)
                                                         have q80 := fun (q44 : Tropic.Cmp q14 q45 q24 q15) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 2 q24 4451 rfl rfl) _ _
                                                           (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) q44 q60 (Tropic.Mag.rootMark q14 q45) :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q39 2 q24 4451 rfl rfl) _
                                                           (Tropic.Mag.plus _ _ _ _ q57 _ q61) (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); have q63 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q39 2 q24 4451 rfl rfl) q62 :);
                                                           have q64 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 q39 q45 q45 _ _ (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) q17 _ (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl)
                                                           (@Tropic.Step.cost_ub q14 q17 q56) (@Tropic.Step.cmp_link q14 q45 q17 _ (@Tropic.Step.cost_lb q14 q17) q20) (@Tropic.Mag.rootMark q14 q45)) _ q63 :);
                                                           have q75 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) :); have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) _ q75
                                                           (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); have q77 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) q76 :); have q78 := (Tropic.Mag.plus _ _ _ _
                                                           (Tropic.Mag.ofUnit _ _ q45 _ q40) _ q77 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) _ _
                                                           (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) q56 q21 _ q78 (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
                                                         have q81 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q14 q39 2 q24 4451 rfl rfl) _ _ q43 (Tropic.Step.cost_ub _ _ q80) q60 (Tropic.Mag.twoMark q14 (Scale.v G))
                                                         have q82 := Tropic.spot_intro q14 q39 13 (Scale.v root) 4451 rfl rfl
                                                         have q84 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q14 q39 _ (@Tropic.Lin.rscale q14 q39 _ _ (@Tropic.spot_intro q14 q39 14 _ 4451 rfl rfl) q15 _
                                                           (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) 1 2 (@Tropic.Op.castRow q14 2)) _ (@Tropic.Lin.radd q14 q39 _ _ (@Tropic.spot_intro q14 q39 15 _ 4451 rfl rfl) _ _ q82 _ _
                                                           (@Tropic.spot_intro q14 q39 14 _ 4451 rfl rfl) (@Tropic.Op.subRow q14 _ _)))
                                                         have q85 := Tropic.spot_intro q14 q39 15 (Tropic.Op.sub q14 2 (Scale.v root)) 4451 rfl rfl
                                                         have q86 := @Iff.mp _ (Tropic.Good q14 true true (Tropic.Op.sub q14 2 (Scale.v root))) (Tropic.Op.leSub q14 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                                         have q89 := fun (q83 : ¬Tropic.Promo q14 true q15 (Scale.v root)) => have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 13)))
                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q82 q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 15))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q85 q86) :);
                                                           (Tropic.Lin.finish q14 q39 true q15 true (Tropic.Pack.spot (Nat.pow 4451 1)) (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 4451 15)) (Tropic.Pack.spot (Nat.pow 4451 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 14))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 4451 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 15))))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q87) 1 (@Tropic.checked q14 q39 _ 4451 rfl rfl)
                                                              (Tropic.Step.pos_one q14) :)
                                                         have q90 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q89)
                                                         have q91 := Tropic.Mag.weak _ _ _ _ _ _ q82 _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) u (Tropic.Step.cmp_link _ q45 _ _ q90 q21) (Tropic.Mag.rootMark q14 (Scale.v G))
                                                         have q95 := fun (q93 : Tropic.Good q14 false false q27) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q93)
                                                         have q104 := fun (q92 : Tropic.Cmp q14 q45 q27 q15) => have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 12 q27 4451 rfl rfl) _ _
                                                           (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) q92 q95 (Tropic.Mag.rootMark q14 q45) :); have q97 := (Tropic.Mag.forceMark _ _ _ _ _
                                                           (Tropic.spot_intro q14 q39 12 q27 4451 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q96) (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q20 q97 :); have q99 := (Tropic.Mag.plus _ _ _ _
                                                           (@Tropic.Mag.weak q14 q39 q45 q45 _ _ (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) q17 _ (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) (@Tropic.Step.cost_ub q14 q17 q56)
                                                           (@Tropic.Step.cmp_link q14 q45 q17 _ (@Tropic.Step.cost_lb q14 q17) q20) (Tropic.Mag.rootMark q14 q45)) _ q98 :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _
                                                           (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q57 _ q99) (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); have q101 := (Tropic.Mag.marked _ _ _ _ _
                                                           (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q40) _ q101 :);
                                                           have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) _ _ (@Tropic.spot_intro q14 q39 16 _ 4451 rfl rfl) q56 q21 _ q102
                                                           (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :)
                                                         have q105 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q14 q39 12 q27 4451 rfl rfl) _ _ q82 (Tropic.Step.cost_ub _ _ q104) q95 (Tropic.Mag.twoMark q14 (Scale.v G))
                                                         have q106 := Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q91 _ q105)
                                                         have q107 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q39 12 q27 4451 rfl rfl) _ q106 (@Tropic.checked q14 q39 _ 4451 rfl rfl)
                                                         have q108 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) (@And.right _ _ root_cmp) q72 q107
                                                         have q109 := Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q81 _ q108)
                                                         have q110 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q14 q39 2 q24 4451 rfl rfl) _ q109 (@Tropic.checked q14 q39 _ 4451 rfl rfl)
                                                         have q111 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q14 q39 2 q24 4451 rfl rfl) q110
                                                         have q112 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q40
                                                         have q113 := Tropic.Mag.times _ _ _ _ q111 100
                                                         have q116 := Tropic.spot_intro q14 q39 9 (Tropic.Op.sub q14 q2 q25) 4451 rfl rfl
                                                         have q117 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q2 q25) cols_cast)
                                                         have q122 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzNeg q14 q39 _ (@Tropic.Lin.radd q14 q39 _ _ q116 q25 _ (Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl) q2 _
                                                           (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) (@Tropic.Op.subRow q14 q2 q25)))
                                                         have q124 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q2 q25) cols_cast)
                                                         have q128 := fun (q126 : Tropic.Good q14 true true q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q20 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q14 _ q25 99 rfl)
                                                           (@Tropic.Step.sign_zero q14 q25 (@Tropic.Step.pow_even q14 _ q25 50 rfl) q126))
                                                         have q130 := fun (q121 : ¬Tropic.Cmp q14 q45 q25 q2) => have q123 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) q121 :);
                                                           have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5))) q123 (Tropic.Pack.spot (Nat.pow 4451 9))
                                                           (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q116 q124) :); (Tropic.Lin.finish q14 q39 true q25 true (Tropic.Pack.spot (Nat.pow 4451 4)) (Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 9)) (Tropic.Pack.spot
                                                                                                                (Nat.pow 4451 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 4451 5))) (Tropic.Pack.spot (Nat.pow 4451 9)))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q125) 0
                                                                                                                (@Tropic.checked q14 q39 _ 4451 rfl rfl) q128 :)
                                                         have q133 := fun (q131 : Tropic.Good q14 false false q25) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q20 (@Iff.mp _ _
                                                           (@Tropic.Step.pow_zero_link q14 _ q25 99 rfl) q131)
                                                         have q134 := Iff.mpr (Tropic.Step.pow_odd q14 q2 q26 5 rfl false) (trop_hnatCast cols)
                                                         have q138 := fun (q120 : Tropic.Good q14 true true q2) => have q135 := (Iff.mpr (Tropic.Step.pow_odd q14 q2 q26 5 rfl true) q120 :); have q136 := (@Iff.mp
                                                           (Tropic.Good q14 false false q26) (Tropic.Good q14 false false q2) (Tropic.Step.pow_zero_link q14 q2 q26 10 rfl) (Tropic.Step.sign_zero _ _ q134 q135) :);
                                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q130) q133 q136 :)
                                                         have q140 := fun (q114 : ¬Tropic.Cmp q14 q45 q2 q25) => have q115 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl) q114 :);
                                                           have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 4))) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 9)))
                                                           (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q116 q117) :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q39 _ q2 _ (@Tropic.Lin.radd q14 q39 _ _
                                                           (@Tropic.spot_intro q14 q39 9 _ 4451 rfl rfl) q25 _ (Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl) q2 _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl)
                                                           (@Tropic.Op.subRow q14 q2 q25))) _ q118 :); (Tropic.Lin.finish q14 q39 true q2 true (Tropic.Pack.spot (Nat.pow 4451 5)) (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl)
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 9)) (Tropic.Pack.spot (Nat.pow 4451 4)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 4)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 9))))) q119 0 (@Tropic.checked q14 q39 _ 4451 rfl rfl) q138 :)
                                                         have q141 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q130) q133
                                                         have q142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl) (Classical.byContradiction q140) q141
                                                           (Tropic.Mag.twoMark q14 (Scale.v G))
                                                         have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q39 _ _ (@Tropic.Mag.ofPow q14 q39 _ _ q43 q25 _ (@Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl) 100 rfl q72)) _ q142
                                                         have q144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 q39 _ _ (@Tropic.Mag.weak q14 q39 _ q45 _ _ q43 q24 _ (Tropic.spot_intro q14 q39 2 q24 4451 rfl rfl)
                                                           (Tropic.Step.cost_lb q14 (hnatCast base)) q72 (Tropic.Mag.twoMark q14 (Scale.v G))) 100) _ q143
                                                         have q145 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q112 _ q113) _ q144
                                                         have q147 := fun (q42 : ¬Tropic.Cmp q14 (Scale.v G) q2 q15) => have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) _ _
                                                           (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) q42 q21 _ q145 (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q146 :)
                                                         have q148 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) (Classical.byContradiction q147) q141
                                                           (Tropic.Mag.rootMark q14 (Scale.v G))
                                                         have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q41 10) _ (Tropic.Mag.times _ _ _ _ q148 11)
                                                         have q152 := Tropic.spot_intro q14 q39 7 (Tropic.Op.sub q14 q7 q26) 4451 rfl rfl
                                                         have q153 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q7 q26) steps_cast)
                                                         have q158 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzNeg q14 q39 _ (@Tropic.Lin.radd q14 q39 _ _ q152 q26 _ (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) q7 _
                                                           (Tropic.spot_intro q14 q39 8 q7 4451 rfl rfl) (@Tropic.Op.subRow q14 q7 q26)))
                                                         have q160 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q7 q26) steps_cast)
                                                         have q164 := fun (q162 : Tropic.Good q14 true true q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q130) q133 (@Iff.mp _ _
                                                           (Tropic.Step.pow_zero_link q14 q2 q26 10 rfl) (@Tropic.Step.sign_zero q14 q26 q134 q162))
                                                         have q166 := fun (q157 : ¬Tropic.Cmp q14 q45 q26 q7) => have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q39 8 q7 4451 rfl rfl) q157 :);
                                                           have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 8))) q159 (Tropic.Pack.spot (Nat.pow 4451 7))
                                                           (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q152 q160) :); (Tropic.Lin.finish q14 q39 true q26 true (Tropic.Pack.spot (Nat.pow 4451 6)) (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 7)) (Tropic.Pack.spot
                                                                                                                (Nat.pow 4451 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 8))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 4451 8))) (Tropic.Pack.spot (Nat.pow 4451 7)))) (Tropic.Lin.plus _ _ _ _ _ q158 _ q161) 0
                                                                                                                (@Tropic.checked q14 q39 _ 4451 rfl rfl) q164 :)
                                                         have q169 := fun (q167 : Tropic.Good q14 false false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q130) q133 (@Iff.mp _ _
                                                           (Tropic.Step.pow_zero_link q14 q2 q26 10 rfl) q167)
                                                         have q172 := fun (q156 : Tropic.Good q14 true true q7) => have q170 := (Tropic.Step.sign_zero q14 q7 (trop_hnatCast steps) q156 :);
                                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q166) q169 q170 :)
                                                         have q174 := fun (q150 : ¬Tropic.Cmp q14 q45 q7 q26) => have q151 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) q150 :);
                                                           have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 6))) q151 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 7)))
                                                           (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q152 q153) :); have q155 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q39 _ q7 _ (@Tropic.Lin.radd q14 q39 _ _
                                                           (@Tropic.spot_intro q14 q39 7 _ 4451 rfl rfl) q26 _ (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) q7 _ (Tropic.spot_intro q14 q39 8 q7 4451 rfl rfl)
                                                           (@Tropic.Op.subRow q14 q7 q26))) _ q154 :); (Tropic.Lin.finish q14 q39 true q7 true (Tropic.Pack.spot (Nat.pow 4451 8)) (Tropic.spot_intro q14 q39 8 q7 4451 rfl rfl)
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 7)) (Tropic.Pack.spot (Nat.pow 4451 6)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 6)))
                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 7))))) q155 0 (@Tropic.checked q14 q39 _ 4451 rfl rfl) q172 :)
                                                         have q175 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q166) q169
                                                         have q176 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 8 q7 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) (Classical.byContradiction q174) q175
                                                           (Tropic.Mag.twoMark q14 (Scale.v G))
                                                         have q177 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q39 _ _ (@Tropic.Mag.ofPow q14 q39 q2 _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) q26 _
                                                           (@Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) 11 rfl q141)) _ q176
                                                         have q179 := fun (q12 : ¬Tropic.Cmp q14 (Scale.v G) q7 q15) => have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 1 q15 4451 rfl rfl) _ _
                                                           (@Tropic.spot_intro q14 _ 8 q7 4451 rfl rfl) q12 q21 _ (Tropic.Mag.plus _ _ _ _ q149 _ q177) (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :)
                                                         have q180 := Tropic.Op.impApp _ _ (@Scale.res_approx G q7) (Classical.byContradiction q179)
                                                         have q181 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q15 q23) (@Iff.refl _) q180
                                                         have q183 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q14 q39 0 q23 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 17 q22 4451 rfl rfl) _ _
                                                           (Tropic.spot_intro q14 q39 8 q7 4451 rfl rfl) (Tropic.Op.subRow q14 q7 q22)
                                                         have q184 := Tropic.Lin.rzPlus _ _ _ q183 _ (@Tropic.Lin.rzNeg q14 q39 _ (@Tropic.Lin.radd q14 q39 _ _ q152 q26 _ (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) q7 _
                                                           (Tropic.spot_intro q14 q39 8 q7 4451 rfl rfl) (@Tropic.Op.subRow q14 q7 q26)))
                                                         have q187 := Tropic.spot_intro q14 q39 19 (Scale.R.val r) 4451 rfl rfl
                                                         have q190 := Tropic.Lin.ofZero _ _ true q37 _ (@Tropic.Lin.rzNeg q14 q39 _ (@Tropic.Lin.radd q14 q39 q37 _ (Tropic.spot_intro q14 q39 29 q37 4451 rfl rfl) q36 _
                                                           (@Tropic.spot_intro q14 q39 28 q36 4451 rfl rfl) q33 _ (@Tropic.spot_intro q14 q39 25 q33 4451 rfl rfl) (@Tropic.Op.subRow q14 q33 q36)))
                                                         have q194 := fun (q192 : ¬Tropic.Good q14 true false (Scale.R.val r)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q14 true true
                                                           (Scale.R.val r)) (Tropic.Op.ltNot q14 q18 (Scale.R.val r)) (Iff.mp (@RTrop.lt G 0 r) rp) (Tropic.Step.sign_cover _ _ q192)
                                                         have q195 := Tropic.Step.prod_sign q14 (Scale.R.val r) q35 q36 (Tropic.Op.divRow q14 (Scale.R.val r) q34) false false (Classical.byContradiction q194) (@Iff.mpr _ _
                                                           (@Tropic.Step.inv_good q14 q34 q35 rfl _ _) (@Tropic.Step.pow_even q14 q29 q34 4 rfl))
                                                         have q196 := Tropic.Lin.ofGood _ _ _ q37 false _ _ (Tropic.spot_intro q14 q39 28 q36 4451 rfl rfl) q195
                                                         let q205 := Scale.R.val q10
                                                         let q206 := Scale.R.val q11
                                                         have q214 := fun (q211 : Tropic.Good q14 false false (Scale.R.val r)) => have q212 := (Tropic.Step.of_zero q14 (Scale.R.val r) true q211 :);
                                                           (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val r)) (¬Tropic.Good q14 true true (Scale.R.val r)) (Tropic.Op.ltNot q14 q18 (Scale.R.val r)) (Iff.mp
                                                              (@RTrop.lt G 0 r) rp) q212 :)
                                                         have q219 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q14 q39 q32 _ (Tropic.spot_intro q14 q39 24 q32 4451 rfl rfl) _ _ (@Tropic.spot_intro q14 q39 23 _ 4451 rfl rfl) 1 4
                                                           (@Tropic.Op.scaleMul q14 _ _ q32 1 4 rfl (@Tropic.Op.castRow q14 4)))
                                                         have q253 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q14 q39 _ (@Tropic.Mag.ofPow q14 q39 q2 _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) q26 _
                                                           (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) 11 rfl q141))
                                                         have q256 := Tropic.Lin.ofZero _ _ true q36 _ (@Tropic.Lin.rzNeg q14 q39 _ (@Tropic.Lin.radd q14 q39 q37 _ (Tropic.spot_intro q14 q39 29 q37 4451 rfl rfl) q36 _
                                                           (Tropic.spot_intro q14 q39 28 q36 4451 rfl rfl) q33 _ (Tropic.spot_intro q14 q39 25 q33 4451 rfl rfl) (@Tropic.Op.subRow q14 q33 q36)))
                                                         have q270 := Tropic.Op.scaleMul q14 100 q30 q31 1 100 rfl (Tropic.Op.castRow q14 100)
                                                         have q271 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q14 q39 22 q31 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 20 q30 4451 rfl rfl) _ _ q270
                                                         have q279 := Tropic.checked q14 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 22)) 1)
                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 20)) 100)))) (Tropic.Pack.spot (Nat.pow 4451 22))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 4451 20)) 100))) 4451 rfl rfl
                                                         have q286 := Tropic.checked q14 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 22)) 1)
                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 20)) 100)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 20))) 100)) (Tropic.Pack.swap
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 22))) 1))) 4451 rfl rfl
                                                         have q304 := Tropic.Lin.ofZero _ _ false q29 _ (@Tropic.Lin.rzNeg q14 q39 _ (@Tropic.Lin.radd q14 q39 q38 _ (Tropic.spot_intro q14 q39 30 q38 4451 rfl rfl) q29 _
                                                           (Tropic.spot_intro q14 q39 18 q29 4451 rfl rfl) q2 _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) (@Tropic.Op.subRow q14 q2 q29)))
                                                         have q311 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q39 q47 _ (@Tropic.Mag.negUnit q14 q39 _ (@Tropic.Mag.ofPow q14 q39 q2 _
                                                           (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) q26 _ (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) 11 rfl q141))) _ (@Tropic.Mag.times q14 q39 q47 _
                                                           (@Tropic.Mag.strong q14 q39 q47 q47 q15 _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) q17 _ (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) q48 q21) 99)
                                                         have q312 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) (Classical.byContradiction q130) q133
                                                           (Tropic.Mag.twoMark q14 q47)
                                                         have q313 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 q39 q47 _ (@Tropic.Mag.weak q14 q39 q47 q45 q17 _ (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) _ _ q43
                                                           (Classical.byContradiction q71) q20 (@Tropic.Mag.twoMark q14 q47)) 100) _ q312
                                                         have q347 := Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q14 q39 _ _ (@Tropic.Mag.times q14 q39 _ _ (@Tropic.Mag.scaleLB q14 q39 _ _ _
                                                           (Tropic.spot_intro q14 q39 2 q24 4451 rfl rfl)) 1100) _ (@Tropic.Mag.times q14 q39 _ _ q81 1100))
                                                         have q348 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q14 q39 _ (@Tropic.Mag.ofPow q14 q39 _ _ q43 q25 _ (Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl) 100 rfl q72))
                                                         have q349 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q348 11) _ q253
                                                         have q351 := Tropic.checked q14 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 0)))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 2)) 1100) (Tropic.Pack.times
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 2)))) 1100))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 3)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 4))))) 11) (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 5)) 11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 6)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 4)))) 11) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 0))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 6)))))))) 4451 rfl rfl
                                                         have q353 := fun (q1 : ¬q10 ≤ q11) => have q200 := (fun (q198 : Tropic.Good q14 true true q37) => q1 (@Iff.mpr _ _ (@RTrop.le G q10 q11) (@Iff.mpr _ _
                                                           (@Tropic.Op.leSub q14 q33 q36) q198)) :); have q202 := (fun (q189 : ¬Tropic.Promo q14 true q37 q33) => have q191 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                           (Tropic.spot_intro q14 q39 25 q33 4451 rfl rfl) q189 :); have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 25))) q191 (Tropic.Pack.spot
                                                           (Nat.pow 4451 28)) q196 :); (Tropic.Lin.finish q14 q39 true q37 true (Tropic.Pack.spot (Nat.pow 4451 29)) (Tropic.spot_intro q14 q39 29 q37 4451 rfl rfl) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 29)) (Tropic.Pack.spot (Nat.pow 4451 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 4451 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 25))) (Tropic.Pack.spot (Nat.pow 4451 28)))) (Tropic.Lin.plus _ _ _ _ _ q190 _ q197) 0
                                                           (@Tropic.checked q14 q39 _ 4451 rfl rfl) q200 :) :); have q203 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q202) :); have q208 := (fun
                                                           (q204 : Tropic.Good q14 false false q37) => have q207 := (@Iff.mpr (q205 ≤ q206) (Tropic.Good q14 true true q37) (Tropic.Op.leSub q14 q33 q36)
                                                           (Tropic.Step.of_zero _ _ true q204) :); (q1 (Iff.mpr (@RTrop.le G q10 q11) q207) :) :); have q210 := (fun (q188 : Tropic.Good q14 false false q29) =>
                                                           Tropic.Step.cmp_link _ q45 _ _ q203 q208 (Tropic.Step.prod_left q14 q29 q32 q33 rfl q188) :); have q215 := (Tropic.Step.prod_nz q14 q29 (Scale.R.val r) q30 rfl q210 q214 :);
                                                           have q216 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q39 18 q29 4451 rfl rfl) _ _ q187 _ _ (Tropic.spot_intro q14 q39 20 q30 4451 rfl rfl) rfl q215 :); have q225 := (fun
                                                           (q223 : Tropic.Good q14 false false q32) => Tropic.Step.cmp_link _ q45 _ _ q203 q208 (Tropic.Step.prod_right q14 q29 q32 q33 rfl q223) :); have q227 := (fun
                                                           (q218 : ¬Tropic.Cmp q14 q45 q32 (Scale.R.val q6 / q22)) => have q220 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q14 q39 23 _ 4451 rfl rfl) q218 :);
                                                           have q221 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 23))) q220 4 :); have q222 := (Tropic.Lin.plus _ _ _ _ _
                                                           (Tropic.Lin.ofZero _ _ false q32 _ q219) _ q221 :); (Tropic.Lin.finish q14 q39 false q32 true (Tropic.Pack.spot (Nat.pow 4451 24)) (Tropic.spot_intro q14 q39 24 q32 4451 rfl rfl)
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 4451 23)) 4)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 23))) 4)) q222 0 (@Tropic.checked q14 q39 _ 4451 rfl rfl) q225 :) :); have q231 := (fun
                                                           (q217 : Tropic.Good q14 false false q22) => have q228 := (Iff.mpr (@Tropic.Step.inv_good q14 q22 _ rfl _ _) q217 :); have q229 := (Tropic.Step.prod_right _ q31 _
                                                           (Scale.R.val q6 / q22) (Tropic.Op.divRow q14 q31 q22) q228 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q227) q225 q229 :) :); have q232 := (Tropic.Mag.ofInv _ _ _ _
                                                           (Tropic.spot_intro q14 q39 17 q22 4451 rfl rfl) _ _ (@Tropic.spot_intro q14 q39 21 _ 4451 rfl rfl) rfl q231 :); have q233 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
                                                           (Tropic.Mag.negUnit _ _ _ q232) :); have q234 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q216 :); have q235 := (Tropic.Mag.plus _ _ _ _ q112 _ (Tropic.Mag.plus _ _ _ _ q234 _ q233) :);
                                                           have q236 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.ofMul q14 q39 q31 _ (@Tropic.spot_intro q14 q39 22 q31 4451 rfl rfl) _ _
                                                           (@Tropic.spot_intro q14 q39 21 _ 4451 rfl rfl) _ _ (@Tropic.spot_intro q14 q39 23 _ 4451 rfl rfl) (Tropic.Op.divRow q14 q31 q22) (@Tropic.Step.cmp_link q14 q45 q32 _
                                                           (Classical.byContradiction q227) q225)) :); have q237 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q14 q39 18 q29 4451 rfl rfl) _ _
                                                           (Tropic.spot_intro q14 q39 24 q32 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 25 q33 4451 rfl rfl) rfl (Tropic.Step.cmp_link _ q45 _ _ q203 q208) :);
                                                           have q238 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q237 :); have q241 := (fun (q239 : Tropic.Good q14 false false q34) => have q240 := (Tropic.Step.prod_left q14 q29 q32 q33 rfl
                                                           (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q14 q29 q34 7 rfl) q239) :); (Tropic.Step.cmp_link _ q45 _ _ q203 q208 q240 :) :); have q242 := (Tropic.Mag.ofInv _ _ _ _
                                                           (Tropic.spot_intro q14 q39 26 q34 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 27 q35 4451 rfl rfl) rfl q241 :); have q243 := (Tropic.Mag.plus _ _ _ _
                                                           (@Tropic.Mag.ofUnit q14 q39 _ _ (@Tropic.Mag.ofPow q14 q39 q29 _ (Tropic.spot_intro q14 q39 18 q29 4451 rfl rfl) q34 _
                                                           (@Tropic.spot_intro q14 q39 26 q34 4451 rfl rfl) 8 rfl q210)) _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q242) :); have q244 := (Tropic.Mag.plus _ _ _ _
                                                           (Tropic.Mag.plus _ _ _ _ q236 _ q238) _ q243 :); have q247 := (fun (q245 : Tropic.Good q14 false false q35) => have q246 := (Tropic.Step.prod_left q14 q29 q32 q33 rfl (@Iff.mp _ _
                                                           (@Tropic.Step.pow_zero_link q14 q29 q34 7 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q14 q34 q35 rfl _ _) q245)) :); (Tropic.Step.cmp_link _ q45 _ _ q203 q208 q246 :) :);
                                                           have q248 := (Tropic.Step.prod_nz q14 (Scale.R.val r) q35 q36 (Tropic.Op.divRow q14 (Scale.R.val r) q34) q214 q247 :); have q249 := (Tropic.Mag.ofMul _ _ _ _ q187 _ _
                                                           (Tropic.spot_intro q14 q39 27 q35 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 28 q36 4451 rfl rfl) (Tropic.Op.divRow q14 (Scale.R.val r) q34) q248 :);
                                                           have q250 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q249) :); have q251 := (Tropic.Mag.plus _ _ _ _ q250 _ (@Tropic.Mag.times q14 q39 _ _
                                                           (@Tropic.Mag.weak q14 q39 _ _ q29 _ (Tropic.spot_intro q14 q39 18 q29 4451 rfl rfl) q15 _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) (@Scale.R.mod G q3) q210
                                                           (Tropic.Mag.rootMark q14 (Scale.v G))) 10) :); have q260 := (fun (q258 : ¬Tropic.Good q14 true false q37) => q1 (@Iff.mpr _ _ (@RTrop.le G q10 q11) (@Iff.mpr _ _
                                                           (Tropic.Op.leSub q14 q33 q36) (@Tropic.Step.sign_cover q14 q37 q258))) :); have q261 := (Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q14 q39 29 q37 4451 rfl rfl)
                                                           (Classical.byContradiction q260) :); have q265 := (fun (q263 : Tropic.Good q14 true true q36) => Tropic.Step.prod_nz q14 (Scale.R.val r) q35 q36 (Tropic.Op.divRow q14
                                                           (Scale.R.val r) q34) q214 q247 (Tropic.Step.sign_zero _ _ q195 q263) :); have q267 := (fun (q255 : ¬Tropic.Cmp q14 q45 q36 q33) =>
                                                           have q257 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q14 q39 25 q33 4451 rfl rfl) q255 :); have q262 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 4451 25))) q257 (Tropic.Pack.spot (Nat.pow 4451 29)) q261 :); (Tropic.Lin.finish q14 q39 true q36 true (Tropic.Pack.spot (Nat.pow 4451 28))
                                                           (Tropic.spot_intro q14 q39 28 q36 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 29)) (Tropic.Pack.spot
                                                           (Nat.pow 4451 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 25))) (Tropic.Pack.spot
                                                           (Nat.pow 4451 29)))) (Tropic.Lin.plus _ _ _ _ _ q256 _ q262) 0 (@Tropic.checked q14 q39 _ 4451 rfl rfl) q265 :) :); have q268 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q14 q39 28 q36 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 25 q33 4451 rfl rfl) (Classical.byContradiction q267) q248 (Tropic.Mag.twoMark q14 (Scale.v G)) :);
                                                           have q281 := (fun (q276 : ¬Tropic.Cmp q14 q45 q30 q31) => have q277 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q39 22 q31 4451 rfl rfl) q276 :);
                                                           have q278 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q39 _ q30 _ (@Tropic.Lin.rzNeg q14 q39 _ q271)) (Tropic.Pack.spot (Nat.pow 4451 22)) q277 :);
                                                           (Tropic.Lin.finish q14 q39 false q30 false (Tropic.Pack.spot (Nat.pow 4451 20)) (Tropic.spot_intro q14 q39 20 q30 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 20)) 100)))) (Tropic.Pack.spot
                                                           (Nat.pow 4451 22))) q278 99 q279 q215 :) :); have q293 := (fun (q269 : ¬Tropic.Cmp q14 q45 q31 q30) => have q272 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                           (Tropic.spot_intro q14 q39 20 q30 4451 rfl rfl) q269 :); have q273 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 4451 20)) q272 100 :);
                                                           have q274 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q271) _ q273 :); have q283 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                           (Tropic.spot_intro q14 q39 20 q30 4451 rfl rfl) q269 :); have q284 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 20))) q283 100 :);
                                                           have q285 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q14 q39 _ q31 _ (@Tropic.Lin.rzNeg q14 q39 _ q271)) _ q284 :); have q288 := (fun
                                                           (q282 : ¬Tropic.Good q14 true true q31) => Tropic.Lin.finish q14 q39 true q31 true (Tropic.Pack.spot (Nat.pow 4451 22)) (Tropic.spot_intro q14 q39 22 q31 4451 rfl rfl)
                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 4451 20)) 100)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 20))) 100)) q285 0 q286 q282 :); have q291 := (fun
                                                           (q275 : Tropic.Good q14 true false q31) => have q289 := (Tropic.Step.sign_zero _ _ q275 (Classical.byContradiction q288) :); (Tropic.Step.cmp_link _ _ _ _
                                                           (Classical.byContradiction q281) q215 q289 :) :); (Tropic.Lin.finish q14 q39 true q31 false (Tropic.Pack.spot (Nat.pow 4451 22)) (Tropic.spot_intro q14 q39 22 q31 4451 rfl rfl)
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 20)) 100)))
                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 20)) 100)) q274 0 (@Tropic.checked q14 q39 _ 4451 rfl rfl) q291 :) :); have q294 := (Tropic.Step.cmp_link _ _ _ _
                                                           (Classical.byContradiction q281) q215 :); have q295 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 22 q31 4451 rfl rfl) _ _
                                                           (Tropic.spot_intro q14 q39 20 q30 4451 rfl rfl) (Classical.byContradiction q293) q294 (Tropic.Mag.twoMark q14 (Scale.v G)) :); have q306 := (Tropic.Mag.plus _ _ _ _
                                                           (@Tropic.Mag.ofUnit q14 q39 q47 _ (Tropic.Mag.negUnit _ _ _ q232)) _ (@Tropic.Mag.ofUnit q14 q39 q47 _ (@Tropic.Mag.ofMul q14 q39 q31 _
                                                           (Tropic.spot_intro q14 q39 22 q31 4451 rfl rfl) _ _ (@Tropic.spot_intro q14 q39 21 _ 4451 rfl rfl) _ _ (@Tropic.spot_intro q14 q39 23 _ 4451 rfl rfl) (Tropic.Op.divRow q14 q31 q22)
                                                           (@Tropic.Step.cmp_link q14 q45 q32 _ (Classical.byContradiction q227) q225))) :); have q307 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q39 q47 _
                                                           (@Tropic.Mag.times q14 q39 q47 _ q54 100) _ (@Tropic.Mag.ofUnit q14 q39 q47 _ q216)) _ q306 :); have q308 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q39 q47 _
                                                           (Tropic.Mag.negUnit _ _ _ q249)) _ (@Tropic.Mag.ofUnit q14 q39 q47 _ (@Tropic.Mag.negUnit q14 q39 _ (@Tropic.Mag.ofPow q14 q39 _ _ q43 q25 _
                                                           (Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl) 100 rfl q72))) :); have q309 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 q39 q47 _ q242) _ q308 :);
                                                           have q310 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q39 q47 _ (@Tropic.Mag.ofUnit q14 q39 q47 _ q237) _ (@Tropic.Mag.ofUnit q14 q39 q47 _ (@Tropic.Mag.ofPow q14 q39 q29 _
                                                           (Tropic.spot_intro q14 q39 18 q29 4451 rfl rfl) q34 _ (Tropic.spot_intro q14 q39 26 q34 4451 rfl rfl) 8 rfl q210))) _ q309 :); have q314 := (Tropic.Mag.weak _ _ _ _ _ _
                                                           (Tropic.spot_intro q14 q39 28 q36 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 25 q33 4451 rfl rfl) (Classical.byContradiction q267) q248 (Tropic.Mag.twoMark q14 q47) :);
                                                           have q331 := (fun (q328 : q205 = q206) => have q329 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q33 q36) q328) :); have q330 := (@Iff.mpr (q205 ≤ q206)
                                                           (Tropic.Good q14 true true q37) (Tropic.Op.leSub q14 q33 q36) q329 :); (q1 (Iff.mpr (@RTrop.le G q10 q11) q330) :) :); have q332 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q10 q11)
                                                           (Iff.mpr (@Iff.refl _) q331) :); have q334 := (fun (q327 : ¬Tropic.Cmp q14 (Scale.v G) q15 q37) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q205 - q206)) (@Iff.refl _) q332 (@Iff.mpr _ _
                                                           (@Iff.refl _) q327) :); have q335 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 29 q37 4451 rfl rfl)
                                                           (Classical.byContradiction q334) q21 (Tropic.Mag.rootMark q14 (Scale.v G)) :); have q336 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q238 _ q335) :);
                                                           have q339 := (fun (q185 : Tropic.Promo q14 true q26 q22) => have q296 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q39 _ _ (@Tropic.Mag.weak q14 q39 _ q45 q26 _
                                                           (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) q22 _ (Tropic.spot_intro q14 q39 17 q22 4451 rfl rfl) (@Tropic.Step.promo_cmp q14 q26 q22 _ q185) q169 (Tropic.Mag.twoMark q14
                                                           (Scale.v G))) _ (@Tropic.Mag.weak q14 q39 _ q45 q32 _ (Tropic.spot_intro q14 q39 24 q32 4451 rfl rfl) _ _ (@Tropic.spot_intro q14 q39 23 _ 4451 rfl rfl)
                                                           (Classical.byContradiction q227) q225 (Tropic.Mag.twoMark q14 (Scale.v G)))) _ (Tropic.Mag.plus _ _ _ _ q268 _ q295) :); have q300 := (fun (q186 : ¬Tropic.Cmp q14
                                                           (Scale.v G) q2 q15) => have q252 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) _ _
                                                           (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) q186 q21 :); have q254 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q252 10) _ q253 :); have q297 := (Tropic.Mag.plus _ _ _ _
                                                           (Tropic.Mag.plus _ _ _ _ q251 _ q254) _ q296 :); have q298 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q235 _ q244) _ q297 :); have q299 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) q186 q21 _ q298 (@Tropic.checked q14 q39 _ 4451 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q299 :) :); have q301 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q300) :); have q302 := (@Iff.mp _ (¬Tropic.Cmp q14
                                                           (Scale.v G) q15 q38) (@Iff.refl _) q301 :); have q320 := (fun (q305 : Tropic.Cmp q14 q45 q29 q2) => have q315 := (Tropic.Mag.plus _ _ _ _ q314 _ (@Tropic.Mag.plus q14 q39 q47 _
                                                           (@Tropic.Mag.times q14 q39 q47 _ (@Tropic.Mag.weak q14 q39 q47 q45 q29 _ (Tropic.spot_intro q14 q39 18 q29 4451 rfl rfl) q2 _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) q305 q210
                                                           (Tropic.Mag.twoMark q14 q47)) 10) _ (@Tropic.Mag.weak q14 q39 q47 q45 q31 _ (Tropic.spot_intro q14 q39 22 q31 4451 rfl rfl) q30 _ (Tropic.spot_intro q14 q39 20 q30 4451 rfl rfl)
                                                           (Classical.byContradiction q293) q294 (Tropic.Mag.twoMark q14 q47))) :); have q316 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 q39 q47 _
                                                           (@Tropic.Mag.weak q14 q39 q47 q45 q26 _ (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) q22 _ (Tropic.spot_intro q14 q39 17 q22 4451 rfl rfl)
                                                           (@Tropic.Step.promo_cmp q14 q26 q22 _ q185) q169 (Tropic.Mag.twoMark q14 q47)) _ (@Tropic.Mag.weak q14 q39 q47 q45 q32 _ (Tropic.spot_intro q14 q39 24 q32 4451 rfl rfl) _ _
                                                           (@Tropic.spot_intro q14 q39 23 _ 4451 rfl rfl) (Classical.byContradiction q227) q225 (Tropic.Mag.twoMark q14 q47))) _ q315 :); have q317 := (Tropic.Mag.plus _ _ _ _
                                                           (Tropic.Mag.plus _ _ _ _ q311 _ q313) _ q316 :); have q318 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q307 _ q310) _ q317 :); have q319 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                           (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 11 q17 4451 rfl rfl) q48 q21 _ q318 (@Tropic.checked q14 q39 _ 4451 rfl rfl) :);
                                                           (Tropic.Mag.finish _ _ q319 :) :); have q321 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) q320 :); have q325 := (fun
                                                           (q303 : ¬Tropic.Cmp q14 q45 q29 q38) => have q322 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q14 q39 30 q38 4451 rfl rfl) q303 :);
                                                           have q323 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5))) q321 (Tropic.Pack.spot (Nat.pow 4451 30)) q322 :);
                                                           (Tropic.Lin.finish q14 q39 false q29 true (Tropic.Pack.spot (Nat.pow 4451 18)) (Tropic.spot_intro q14 q39 18 q29 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 30)) (Tropic.Pack.spot (Nat.pow 4451 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 5))) (Tropic.Pack.spot (Nat.pow 4451 30)))) (Tropic.Lin.plus _ _ _ _ _ q304 _ q323) 0
                                                           (@Tropic.checked q14 q39 _ 4451 rfl rfl) q210 :) :); have q326 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q325) q210 :);
                                                           have q337 := (Tropic.Mag.plus _ _ _ _ q336 _ (@Tropic.Mag.plus q14 q39 _ _ (@Tropic.Mag.weak q14 q39 _ _ q32 _ (Tropic.spot_intro q14 q39 24 q32 4451 rfl rfl) q15 _
                                                           (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) (@Scale.R.mod G q9) q225 (Tropic.Mag.rootMark q14 (Scale.v G))) _ (@Tropic.Mag.plus q14 q39 _ _ (@Tropic.Mag.weak q14 q39 _ q45 q37 _
                                                           (Tropic.spot_intro q14 q39 29 q37 4451 rfl rfl) q33 _ (Tropic.spot_intro q14 q39 25 q33 4451 rfl rfl) q203 q208 (Tropic.Mag.twoMark q14 (Scale.v G))) _
                                                           (@Tropic.Mag.weak q14 q39 _ q45 q29 _ (Tropic.spot_intro q14 q39 18 q29 4451 rfl rfl) q38 _ (Tropic.spot_intro q14 q39 30 q38 4451 rfl rfl) (Classical.byContradiction q325) q210
                                                           (Tropic.Mag.twoMark q14 (Scale.v G))))) :); have q338 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 30 q38 4451 rfl rfl) _ _
                                                           (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) q302 q326 _ q337 (@Tropic.checked q14 q39 _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ q338 :) :);
                                                           have q340 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q39 17 q22 4451 rfl rfl) q339 :); have q341 := (Tropic.Lin.plus _ _ _ _ _
                                                           (Tropic.Lin.ofZero _ _ true q26 _ q184) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 17))) q340 :); have q345 := (fun (q182 : ¬Tropic.Promo q14 true q26 q23) =>
                                                           have q342 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q14 q39 0 q23 4451 rfl rfl) q182 :); have q343 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 4451 0))) q342 (Tropic.Pack.spot (Nat.pow 4451 7)) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q152 q160) :); (Tropic.Lin.finish q14 q39 true q26 true (Tropic.Pack.spot
                                                           (Nat.pow 4451 6)) (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 4451 0)) (Tropic.Pack.spot (Nat.pow 4451 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 4451 7)) (Tropic.Pack.spot (Nat.pow 4451 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 4451 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 0))) (Tropic.Pack.spot (Nat.pow 4451 7)))) (Tropic.Lin.plus _ _ _ _ _ q341 _ q343) 0
                                                           (@Tropic.checked q14 q39 _ 4451 rfl rfl) q164 :) :); have q346 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q345) :); have q350 := (Tropic.Mag.plus _ _ _ _ q349 _
                                                           (@Tropic.Mag.plus q14 q39 _ _ (@Tropic.Mag.times q14 q39 _ _ (@Tropic.Mag.weak q14 q39 _ q45 q25 _ (Tropic.spot_intro q14 q39 4 q25 4451 rfl rfl) q2 _
                                                           (Tropic.spot_intro q14 q39 5 q2 4451 rfl rfl) (Classical.byContradiction q130) q133 (Tropic.Mag.twoMark q14 (Scale.v G))) 11) _ (@Tropic.Mag.weak q14 q39 _ q45 q26 _
                                                           (Tropic.spot_intro q14 q39 6 q26 4451 rfl rfl) q23 _ (Tropic.spot_intro q14 q39 0 q23 4451 rfl rfl) q346 q169 (Tropic.Mag.twoMark q14 (Scale.v G)))) :);
                                                           have q352 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q14 q39 0 q23 4451 rfl rfl) _ _ (Tropic.spot_intro q14 q39 1 q15 4451 rfl rfl) q181
                                                           (Tropic.Step.cmp_link _ q45 _ _ q346 q169) _ (Tropic.Mag.plus _ _ _ _ q347 _ q350) q351 :); (Tropic.Mag.finish _ _ q352 :)
                                                         exact Classical.byContradiction q353), ?_⟩
  have e : G.res chunks * G.res cols = 2^60 * G.res steps := by
    have h : (chunks:ℝˢ)*cols=2^60*steps := by rw [chunks_cast,steps_cast]; ring
    rw [← Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Hy ℝ) := hnatCast chunks
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Slack 700000000
                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                               (Tropic.Step.of_zero q5 q6 true q3)
                             let q9 := Tropic.Step.one q5
                             have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
                             let q11 := Tropic.Step.cost q5 (Scale.v root)
                             have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q13 : (Hy ℝ) := hnatCast cols
                             let q14 : (Tropic.Basis q5) := { base := 4289, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v root) fun h => q2))
                                                                (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => 2) fun h => 2 ^ 60) (Tropic.fork q5 6 (fun h => q13) fun h => q13 ^ 10))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8
                               (fun h => 2 ^ 60 * q13 ^ 10) fun h => hnatCast base) (Tropic.fork q5 10 (fun h => hnatCast base ^ 100) fun h => Tropic.Op.sub q5 2 (Scale.v root))) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h =>
                               Tropic.Op.sub q5 q2 (2 ^ 60 * q13 ^ 10)) fun h => Tropic.Op.sub q5 (hnatCast base) q6) (Tropic.fork q5 14 (fun h => q6) fun h => Tropic.Op.sub q5 q13 (hnatCast base ^ 100)))) }
                             have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl)
                             have q16 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q15)
                             have q17 := Tropic.spot_intro q5 q14 5 ((2 ^ 60 : (Hy ℝ)) :) 4289 rfl rfl
                             have q20 := fun (q18 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q18)
                             have q21 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q14 4 2 4289 rfl rfl) _ _ q17 _ rfl q20
                             have q22 := Tropic.Mag.times _ _ _ _ q16 1059
                             have q23 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q21
                             have q24 := Tropic.spot_intro q5 q14 7 (q13 ^ 10 :) 4289 rfl rfl
                             let q27 := Tropic.Step.two q5
                             have q28 := Tropic.spot_intro q5 q14 12 (Tropic.Op.sub q5 q2 (2 ^ 60 * q13 ^ 10) :) 4289 rfl rfl
                             have q29 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) chunks_cast)
                             have q43 := Tropic.spot_intro q5 q14 9 (hnatCast base) 4289 rfl rfl
                             have q45 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 13 _ 4289 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 14 q6 4289 rfl rfl) _ _ q43
                               (@Tropic.Op.subRow q5 _ q6)))
                             have q46 := Tropic.spot_intro q5 q14 13 (Tropic.Op.sub q5 (hnatCast base) q6) 4289 rfl rfl
                             have q47 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) base_cast)
                             have q50 := fun (q44 : ¬Tropic.Cmp q5 q27 q6 (hnatCast base)) => have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 9))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q43 q44)
                               (Tropic.Pack.spot (Nat.pow 4289 13)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q46 q47) :);
                               (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 4289 14)) (Tropic.spot_intro q5 q14 14 q6 4289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 4289 13)) (Tropic.Pack.spot (Nat.pow 4289 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 9)))
                                  (Tropic.Pack.spot (Nat.pow 4289 13)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q48) 0 (@Tropic.checked q5 q14 _ 4289 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                               (@Slack_growth _))) :)
                             have q51 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q8
                             have q52 := Tropic.spot_intro q5 q14 2 (Scale.v root) 4289 rfl rfl
                             have q54 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (Tropic.spot_intro q5 q14 4 2 4289 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl) 1 2
                               (Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 11 _ 4289 rfl rfl) _ _ q52 _ _ (Tropic.spot_intro q5 q14 4 2 4289 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                             have q55 := Tropic.spot_intro q5 q14 11 (Tropic.Op.sub q5 2 (Scale.v root)) 4289 rfl rfl
                             have q56 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v root))) (Tropic.Op.leSub q5 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                             have q59 := fun (q53 : ¬Tropic.Promo q5 true q9 (Scale.v root)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q52 q53)
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q55 q56) :);
                               (Tropic.Lin.finish q5 q14 true q9 true (Tropic.Pack.spot (Nat.pow 4289 1)) (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                  (Tropic.Pack.spot (Nat.pow 4289 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4289 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 11))
                                  (Tropic.Pack.spot (Nat.pow 4289 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 4289 11))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 1 (@Tropic.checked q5 q14 _ 4289 rfl rfl) (Tropic.Step.pos_one q5) :)
                             have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                             have q61 := Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl) u (Tropic.Step.cmp_link _ q27 _ _ q60 q10) (Tropic.Mag.rootMark q5 (Scale.v G))
                             have q65 := fun (q63 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q63)
                             have q69 := Tropic.spot_intro q5 q14 10 ((hnatCast base ^ 100 : (Hy ℝ)) :) 4289 rfl rfl
                             have q70 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofPow _ _ _ _ q43 _ _ q69 _ rfl q51)
                             have q76 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
                             have q78 := fun (q72 : ¬Tropic.Cmp q5 q27 2 q9) => have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl) q72 :); have q74 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 4289 1))) q73 2 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ _ _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _
                               (Tropic.spot_intro q5 q14 4 2 4289 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl) 1 2 (Tropic.Op.castRow q5 2)))) _ q74 :);
                               (Tropic.Lin.finish q5 q14 true 2 true (Tropic.Pack.spot (Nat.pow 4289 4)) (Tropic.spot_intro q5 q14 4 2 4289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 4289 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4289 1)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 1))) 2)) q75 0
                                  (@Tropic.checked q5 q14 _ 4289 rfl rfl) q76 :)
                             have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 4 2 4289 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl) (Classical.byContradiction q78) q20 (Tropic.Mag.twoMark q5 (Scale.v G))
                             have q81 := Tropic.spot_intro q5 q14 15 (Tropic.Op.sub q5 q13 (hnatCast base ^ 100) :) 4289 rfl rfl
                             have q82 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 _) cols_cast)
                             have q86 := Tropic.Step.prod_sign q5 q2 q13 (q2 * q13) rfl false false (trop_hnatCast chunks) (trop_hnatCast cols)
                             have q104 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 1))) 1059) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4289 4)) 60) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 4289 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4289 6)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 7)))) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 5)) (Tropic.Pack.spot (Nat.pow 4289 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 9)))) 1000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                               (Nat.pow 4289 9)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 10)))) 10)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 4289 3)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 4)))) 60) (Tropic.Pack.times (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 4289 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 6)))) 10)))))) 4289 rfl rfl
                             have q106 := fun (q1 : ¬Scale.Mod G q2) => have q35 := (fun (q33 : Tropic.Good q5 true true q2) => have q34 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast chunks) q33 :); (Tropic.Step.cmp_z q5
                               (Scale.v G) q2 q9 q1 q34 :) :); have q37 := (fun (q26 : (¬Tropic.Cmp q5 q27 q2 (2 ^ 60 * q13 ^ 10) :)) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                               (@Tropic.spot_intro q5 q14 8 _ 4289 rfl rfl) q26 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 8))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 12)))
                               (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q28 q29) :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q2 _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 12 _ 4289 rfl rfl) _ _
                               (@Tropic.spot_intro q5 q14 8 _ 4289 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 3 q2 4289 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q31 :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 4289 3))
                               (Tropic.spot_intro q5 q14 3 q2 4289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 12)) (Tropic.Pack.spot (Nat.pow 4289 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 4289 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 12))))) q32 0 (@Tropic.checked q5 q14 _ 4289 rfl rfl) q35 :) :);
                               have q39 := (fun (q25 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) (@Tropic.Step.prod_right q5 _ _ _ rfl
                               (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q13 _ 9 rfl) q25)) :); have q40 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q14 6 q13 4289 rfl rfl) _ _ q24 _ rfl q39 :);
                               have q41 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q40) _ (@Tropic.Mag.ofUnit q5 q14 _ _ (@Tropic.Mag.ofMul q5 q14 _ _ q17 _ _ q24 _ _ (@Tropic.spot_intro q5 q14 8 _ 4289 rfl rfl) rfl
                               (@Tropic.Step.cmp_link q5 q27 q2 _ (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1)))) :); have q42 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) _ q41 :);
                               have q89 := (fun (q85 : Tropic.Good q5 true true q13) => have q87 := (Tropic.Step.prod_sign q5 q2 q13 (q2 * q13) rfl false true (trop_hnatCast chunks) q85 :); (Tropic.Step.prod_nz q5 q2 q13 (q2 * q13)
                               (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q2 * q13)) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) q39 (Tropic.Step.sign_zero _ _ q86 q87) :) :); have q91 := (fun (q80 : (¬Tropic.Cmp q5 q27 q13
                               (hnatCast base ^ 100) :)) => have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 10))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q69 q80) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 4289 15))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q81 q82) :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q13 _ (@Tropic.Lin.radd q5 q14 _ _
                               (@Tropic.spot_intro q5 q14 15 _ 4289 rfl rfl) _ _ q69 q13 _ (Tropic.spot_intro q5 q14 6 q13 4289 rfl rfl) (@Tropic.Op.subRow q5 q13 _))) _ q83 :); (Tropic.Lin.finish q5 q14 true q13 true (Tropic.Pack.spot
                               (Nat.pow 4289 6)) (Tropic.spot_intro q5 q14 6 q13 4289 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4289 15)) (Tropic.Pack.spot (Nat.pow 4289 10)))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4289 15))))) q84 0
                               (@Tropic.checked q5 q14 _ 4289 rfl rfl) q89 :) :); have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 6 q13 4289 rfl rfl) _ _ q69 (Classical.byContradiction q91) q39 (Tropic.Mag.twoMark q5
                               (Scale.v G)) :); have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q79 60) _ (Tropic.Mag.times _ _ _ _ q92 10) :); have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q14 _ q27 q2 _
                               (Tropic.spot_intro q5 q14 3 q2 4289 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 8 _ 4289 rfl rfl) (Classical.byContradiction q37) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) (Tropic.Mag.twoMark q5
                               (Scale.v G))) _ q93 :); have q97 := (fun (q62 : Tropic.Cmp q5 q27 q11 q9) => have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 4289 rfl rfl) _ _
                               (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl) q62 q65 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q67 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 4289 rfl rfl) _
                               (Tropic.Mag.plus _ _ _ _ q16 _ q66) (@Tropic.checked q5 q14 _ 4289 rfl rfl) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl)
                               (@And.right _ _ root_cmp) q51 q67 :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q68 1000) _ (Tropic.Mag.times _ _ _ _ q70 10) :); have q95 := (Tropic.Mag.plus _ _ _ _ q42 _
                               (Tropic.Mag.plus _ _ _ _ q71 _ q94) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q2 4289 rfl rfl) q1 q10 _ q95
                               (@Tropic.checked q5 q14 _ 4289 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q5 q14 0 q11 4289 rfl rfl) _ _ q52 (Tropic.Step.cost_ub _ _ q97) q65
                               (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q99 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q61 _ q98) :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _
                               (Tropic.spot_intro q5 q14 0 q11 4289 rfl rfl) _ q99 (@Tropic.checked q5 q14 _ 4289 rfl rfl) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl)
                               (@And.right _ _ root_cmp) q51 q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q101 1000) _ (Tropic.Mag.times _ _ _ _ q70 10) :); have q103 := (Tropic.Mag.plus _ _ _ _ q42 _
                               (Tropic.Mag.plus _ _ _ _ q102 _ q94) :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q9 4289 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q2 4289 rfl rfl) q1 q10 _ q103 q104 :);
                               (Tropic.Mag.finish _ _ q105 :)
                             exact Classical.byContradiction q106)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 : (Hy ℝ) := hnatCast cols
                                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                         let q6 := Slack 700000000
                                                                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                                           (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                         let q9 := Tropic.Step.one q5
                                                                         have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
                                                                         let q11 := Tropic.Step.cost q5 (Scale.v root)
                                                                         have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         let q13 : (Tropic.Basis q5) := { base := 405, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q9) (Tropic.fork q5 2 (fun h =>
                                                                                                            Scale.v root) (Tropic.fork q5 3 (fun h => q2) fun h => hnatCast base))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h =>
                                                                           hnatCast base ^ 100) (Tropic.fork q5 6 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v root))) (Tropic.fork q5 8 (fun h => Tropic.Op.sub q5 (hnatCast base) q6)
                                                                           (Tropic.fork q5 9 (fun h => q6) fun h => Tropic.Op.sub q5 q2 (hnatCast base ^ 100)))) }
                                                                         have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q13 1 q9 405 rfl rfl)
                                                                         have q15 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q14)
                                                                         have q16 := Tropic.spot_intro q5 q13 4 (hnatCast base) 405 rfl rfl
                                                                         have q17 := Tropic.spot_intro q5 q13 5 ((hnatCast base ^ 100 : (Hy ℝ)) :) 405 rfl rfl
                                                                         let q19 := Tropic.Step.two q5
                                                                         have q20 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 8 _ 405 rfl rfl) q6 _
                                                                           (Tropic.spot_intro q5 q13 9 q6 405 rfl rfl) _ _ q16 (@Tropic.Op.subRow q5 _ q6)))
                                                                         have q21 := Tropic.spot_intro q5 q13 8 (Tropic.Op.sub q5 (hnatCast base) q6) 405 rfl rfl
                                                                         have q22 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) base_cast)
                                                                         have q25 := fun (q18 : ¬Tropic.Cmp q5 q19 q6 (hnatCast base)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 4)))
                                                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q18) (Tropic.Pack.spot (Nat.pow 405 8)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q21 q22) :);
                                                                           (Tropic.Lin.finish q5 q13 true q6 true (Tropic.Pack.spot (Nat.pow 405 9)) (Tropic.spot_intro q5 q13 9 q6 405 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 8)) (Tropic.Pack.spot (Nat.pow 405 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 4)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 4))) (Tropic.Pack.spot (Nat.pow 405 8)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0
                                                                              (@Tropic.checked q5 q13 _ 405 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))) :)
                                                                         have q26 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q8
                                                                         have q27 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofPow _ _ _ _ q16 _ _ q17 _ rfl q26)
                                                                         have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q15 99) _ q27
                                                                         have q29 := Tropic.spot_intro q5 q13 2 (Scale.v root) 405 rfl rfl
                                                                         have q31 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.rscale q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 405 rfl rfl) q9 _
                                                                           (Tropic.spot_intro q5 q13 1 q9 405 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 7 _ 405 rfl rfl) _ _ q29 _ _
                                                                           (@Tropic.spot_intro q5 q13 6 _ 405 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                         have q32 := Tropic.spot_intro q5 q13 7 (Tropic.Op.sub q5 2 (Scale.v root)) 405 rfl rfl
                                                                         have q33 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v root))) (Tropic.Op.leSub q5 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                                                         have q36 := fun (q30 : ¬Tropic.Promo q5 true q9 (Scale.v root)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 2)))
                                                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 7))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q32 q33) :);
                                                                           (Tropic.Lin.finish q5 q13 true q9 true (Tropic.Pack.spot (Nat.pow 405 1)) (Tropic.spot_intro q5 q13 1 q9 405 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 405 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 405 1)) 2)))
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 7)) (Tropic.Pack.spot (Nat.pow 405 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 6)))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 7)))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 1 (@Tropic.checked q5 q13 _ 405 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                                         have q37 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
                                                                         have q38 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q5 q13 1 q9 405 rfl rfl) u (Tropic.Step.cmp_link _ q19 _ _ q37 q10) (Tropic.Mag.rootMark q5
                                                                           (Scale.v G))
                                                                         have q42 := fun (q40 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q40)
                                                                         have q47 := Tropic.spot_intro q5 q13 10 (Tropic.Op.sub q5 q2 (hnatCast base ^ 100) :) 405 rfl rfl
                                                                         have q48 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) cols_cast)
                                                                         have q52 := Tropic.Step.pow_zero_link q5 q2 (q2 ^ 11 :) 10 rfl
                                                                         have q53 := Tropic.Step.pow_odd q5 q2 (q2 ^ 11 :) 5 rfl false
                                                                         have q69 := Tropic.checked q5 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 1))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 1))) 99) (Tropic.Pack.plus (Tropic.Pack.times
                                                                           (Tropic.Pack.spot (Nat.pow 405 4)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 405 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 4)))) 100) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 5)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 405 3))))))) 405 rfl rfl
                                                                         have q71 := fun (q1 : ¬Scale.Mod G q2) => have q57 := (fun (q51 : Tropic.Good q5 true true q2) => have q54 := (Iff.mpr (Tropic.Step.pow_odd q5 q2
                                                                           (q2 ^ 11 :) 5 rfl true) q51 :); have q55 := (Tropic.Step.sign_zero _ _ (Iff.mpr q53 (trop_hnatCast cols)) q54 :); have q56 := (@Iff.mp (Tropic.Good q5 false false
                                                                           (q2 ^ 11) :) (Tropic.Good q5 false false q2) q52 q55 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1 q56 :) :); have q59 := (fun (q46 : (¬Tropic.Cmp q5 q19 q2
                                                                           (hnatCast base ^ 100) :)) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 5)))
                                                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q47 q48) :);
                                                                           have q50 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q13 _ q2 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 10 _ 405 rfl rfl) _ _ q17 q2 _
                                                                           (Tropic.spot_intro q5 q13 3 q2 405 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q49 :); (Tropic.Lin.finish q5 q13 true q2 true (Tropic.Pack.spot (Nat.pow 405 3))
                                                                           (Tropic.spot_intro q5 q13 3 q2 405 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 405 10)) (Tropic.Pack.spot
                                                                           (Nat.pow 405 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 405 5))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 405 10))))) q50 0 (@Tropic.checked q5 q13 _ 405 rfl rfl) q57 :) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q13 3 q2 405 rfl rfl) _ _ q17 (Classical.byContradiction q59) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) (Tropic.Mag.twoMark q5
                                                                           (Scale.v G)) :); have q63 := (fun (q39 : Tropic.Cmp q5 q19 q11 q9) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 0 q11 405 rfl rfl) _ _
                                                                           (Tropic.spot_intro q5 q13 1 q9 405 rfl rfl) q39 q42 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q13 0 q11 405 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q15 _ q43) (@Tropic.checked q5 q13 _ 405 rfl rfl) :);
                                                                           have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q13 1 q9 405 rfl rfl) (@And.right _ _ root_cmp) q26 q44 :);
                                                                           have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q45 100) _ q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q13 1 q9 405 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q2 405 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q28 _ q61)
                                                                           (@Tropic.checked q5 q13 _ 405 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :) :); have q64 := (Tropic.Mag.weak _ _ _ q19 _ _
                                                                           (Tropic.spot_intro q5 q13 0 q11 405 rfl rfl) _ _ q29 (Tropic.Step.cost_ub _ _ q63) q42 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                           have q65 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q38 _ q64) :); have q66 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                           (Tropic.spot_intro q5 q13 0 q11 405 rfl rfl) _ q65 (@Tropic.checked q5 q13 _ 405 rfl rfl) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _
                                                                           (Tropic.spot_intro q5 q13 1 q9 405 rfl rfl) (@And.right _ _ root_cmp) q26 q66 :); have q68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q67 100) _ q60 :);
                                                                           have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q13 1 q9 405 rfl rfl) _ _ (Tropic.spot_intro q5 q13 3 q2 405 rfl rfl) q1 q10 _
                                                                           (Tropic.Mag.plus _ _ _ _ q28 _ q68) q69 :); (Tropic.Mag.finish _ _ q70 :)
                                                                         exact Classical.byContradiction q71)), h, Scale.res_mul (by 
                                                                  (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                   let q6 := Slack 700000000
                                                                   have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                                     (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                   let q9 := Tropic.Step.one q5
                                                                   have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
                                                                   have q11 := Tropic.spot_intro q5 (({ base := 243, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => 2 ^ 60) fun h =>
                                                                     2) } : (Tropic.Basis q5)) :) 0 q9 243 rfl rfl
                                                                   have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                                                                   have q13 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q12) 59
                                                                   have q17 := Tropic.spot_intro q5 (({ base := 243, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => 2 ^ 60) fun h =>
                                                                     2) } : (Tropic.Basis q5)) :) 2 2 243 rfl rfl
                                                                   have q18 := Tropic.spot_intro q5 (({ base := 243, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => 2 ^ 60) fun h => 2) } : (Tropic.Basis q5)) :) 1
                                                                     ((2 ^ 60 : (Hy ℝ)) :) 243 rfl rfl
                                                                   have q19 := @Eq.refl (NSA.Obj.El (fixed ℝ)) ((2 ^ 60 : (Hy ℝ)) :)
                                                                   have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 _ _ _ q17 q9 _ q11 1 2 (@Tropic.Op.castRow q5 2))
                                                                   have q23 := Tropic.Lin.ofZero q5 (({ base := 243, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => 2 ^ 60) fun h => 2) } : (Tropic.Basis q5)) :) true 2
                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 243 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                     (Nat.pow 243 0)) 2)))) q22
                                                                   have q25 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
                                                                   have q27 := fun (q21 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) 2 q9) => have q24 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 243 0)))
                                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q21) 2 :); (Tropic.Lin.finish q5 (({ base := 243, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => 2 ^ 60)
                                                                                                                               fun h => 2) } : (Tropic.Basis q5)) :) true 2 true (Tropic.Pack.spot (Nat.pow 243 2)) q17 (Tropic.Pack.plus
                                                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 243 2)) 1) (Tropic.Pack.swap
                                                                                                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 243 0)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                                               (Tropic.Pack.spot (Nat.pow 243 0))) 2)) (Tropic.Lin.plus _ _ _ _ _ q23 _ q24) 0
                                                                                                                               (@Tropic.checked q5 _ _ 243 rfl rfl) q25 :)
                                                                   have q30 := Tropic.checked q5 (({ base := 243, env := Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => 2 ^ 60) fun h => 2) } : (Tropic.Basis q5)) :)
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 243 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 243 0)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 243 0))) 59) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 243 2)) 60) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 243 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 243 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 243 2)))) 60)))) 243 rfl rfl
                                                                   have q32 := fun (q1 : (¬Scale.Mod G (2 ^ 60) :)) => have q16 := (fun (q14 : Tropic.Good q5 false false 2) => Tropic.Step.cmp_z q5 (Scale.v G) ((2 ^ 60 : (Hy ℝ)) :) q9 q1
                                                                     (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 _ _ 59 rfl) q14) :); have q20 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofPow _ _ _ _ q17 _ _ q18 _ q19 q16) :);
                                                                     have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q11 (Classical.byContradiction q27) q16 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q29 := (Tropic.Mag.plus _ _ _ _ q20 _
                                                                     (Tropic.Mag.times _ _ _ _ q28 60) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q18 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q13 _ q29) q30 :);
                                                                     (Tropic.Mag.finish _ _ q31 :)
                                                                   exact Classical.byContradiction q32)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                              let q2 : (Hy ℝ) := hnatCast steps
                                                                                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                              let q6 := Slack 700000000
                                                                                                              have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5
                                                                                                                (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                                                                              let q9 := Tropic.Step.one q5
                                                                                                              have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
                                                                                                              let q11 := Tropic.Step.cost q5 (Scale.v root)
                                                                                                              let q12 : (Hy ℝ) := hnatCast cols
                                                                                                              have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                              let q14 : (Tropic.Basis q5) := { base := 4449, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q11)
                                                                                                                                                 (Tropic.fork q5 1 (fun h => q9) fun h => Scale.v root)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                                                                                                                 (fun h => q2) fun h => q12) (Tropic.fork q5 5 (fun h => q12 ^ 11) fun h => hnatCast base)))
                                                                                                                                                 (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => hnatCast base ^ 100) (Tropic.fork q5 8 (fun h =>
                                                                                                                2) fun h => Tropic.Op.sub q5 2 (Scale.v root))) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5 q2 (q12 ^ 11))
                                                                                                                fun h => Tropic.Op.sub q5 (hnatCast base) q6) (Tropic.fork q5 12 (fun h => q6) fun h => Tropic.Op.sub q5 q12
                                                                                                                (hnatCast base ^ 100)))) }
                                                                                                              have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q9 4449 rfl rfl)
                                                                                                              have q16 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q15)
                                                                                                              have q17 := Tropic.spot_intro q5 q14 5 (q12 ^ 11 :) 4449 rfl rfl
                                                                                                              let q20 := Tropic.Step.two q5
                                                                                                              have q21 := Tropic.spot_intro q5 q14 10 (Tropic.Op.sub q5 q2 (q12 ^ 11) :) 4449 rfl rfl
                                                                                                              have q22 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) steps_cast)
                                                                                                              let q27 : (Hy ℝ) := 2 ^ 60
                                                                                                              have q30 := fun (q26 : Tropic.Good q5 false false q27) => have q28 := (Tropic.Step.of_zero q5 2 true (@Iff.mp _ _
                                                                                                                (@Tropic.Step.pow_zero_link q5 _ q27 59 rfl) q26) :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) q28 :)
                                                                                                              have q31 := Tropic.Step.prod_sign q5 q27 q2 (q27 * q2) rfl false false (Tropic.Step.pow_even q5 2 q27 30 rfl)
                                                                                                                (trop_hnatCast steps)
                                                                                                              have q40 := Tropic.spot_intro q5 q14 6 (hnatCast base) 4449 rfl rfl
                                                                                                              have q42 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q5 q14 _ (@Tropic.Lin.radd q5 q14 _ _
                                                                                                                (@Tropic.spot_intro q5 q14 11 _ 4449 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 12 q6 4449 rfl rfl) _ _ q40
                                                                                                                (@Tropic.Op.subRow q5 _ q6)))
                                                                                                              have q43 := Tropic.spot_intro q5 q14 11 (Tropic.Op.sub q5 (hnatCast base) q6) 4449 rfl rfl
                                                                                                              have q44 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q6) base_cast)
                                                                                                              have q47 := fun (q41 : ¬Tropic.Cmp q5 q20 q6 (hnatCast base)) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 4449 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q40 q41) (Tropic.Pack.spot (Nat.pow 4449 11))
                                                                                                                (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q43 q44) :);
                                                                                                                (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 4449 12)) (Tropic.spot_intro q5 q14 12 q6 4449 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 11))
                                                                                                                   (Tropic.Pack.spot (Nat.pow 4449 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 6))))) (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 6))) (Tropic.Pack.spot (Nat.pow 4449 11))))
                                                                                                                   (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 0 (@Tropic.checked q5 q14 _ 4449 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5
                                                                                                                (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))) :)
                                                                                                              have q48 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q8
                                                                                                              have q49 := Tropic.spot_intro q5 q14 2 (Scale.v root) 4449 rfl rfl
                                                                                                              have q51 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _
                                                                                                                (@Tropic.spot_intro q5 q14 8 _ 4449 rfl rfl) q9 _ (Tropic.spot_intro q5 q14 1 q9 4449 rfl rfl) 1 2 (Tropic.Op.castRow q5 2)) _
                                                                                                                (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 9 _ 4449 rfl rfl) _ _ q49 _ _
                                                                                                                (@Tropic.spot_intro q5 q14 8 _ 4449 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                                                              have q52 := Tropic.spot_intro q5 q14 9 (Tropic.Op.sub q5 2 (Scale.v root)) 4449 rfl rfl
                                                                                                              have q53 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v root))) (Tropic.Op.leSub q5 2 (Scale.v root))
                                                                                                                (Scale.two_le (SlackS 700000000))
                                                                                                              have q56 := fun (q50 : ¬Tropic.Promo q5 true q9 (Scale.v root)) => have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 4449 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q50) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 4449 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q52 q53) :);
                                                                                                                (Tropic.Lin.finish q5 q14 true q9 true (Tropic.Pack.spot (Nat.pow 4449 1)) (Tropic.spot_intro q5 q14 1 q9 4449 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4449 8)) 1)
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4449 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.spot (Nat.pow 4449 9)) (Tropic.Pack.spot (Nat.pow 4449 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 4449 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 2))) (Tropic.Pack.swap
                                                                                                                   (Tropic.Pack.spot (Nat.pow 4449 9))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q54) 1 (@Tropic.checked q5 q14 _ 4449 rfl rfl)
                                                                                                                   (Tropic.Step.pos_one q5) :)
                                                                                                              have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                                                                                                              have q58 := Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ (Tropic.spot_intro q5 q14 1 q9 4449 rfl rfl) u
                                                                                                                (Tropic.Step.cmp_link _ q20 _ _ q57 q10) (Tropic.Mag.rootMark q5 (Scale.v G))
                                                                                                              have q62 := fun (q60 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q60)
                                                                                                              have q69 := Tropic.spot_intro q5 q14 7 ((hnatCast base ^ 100 : (Hy ℝ)) :) 4449 rfl rfl
                                                                                                              have q70 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofPow _ _ _ _ q40 _ _ q69 _ rfl q48)
                                                                                                              have q73 := Tropic.spot_intro q5 q14 13 (Tropic.Op.sub q5 q12 (hnatCast base ^ 100) :) 4449 rfl rfl
                                                                                                              have q74 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q12 _) cols_cast)
                                                                                                              have q93 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 3)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 4449 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 4449 1))) 1099) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4449 4)) 11)
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 5)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 1))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 6)))) 1100))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4449 6)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 7)))) 11)
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 3))))
                                                                                                                (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 4449 4)))) 11))))) 4449 rfl rfl
                                                                                                              have q95 := fun (q1 : ¬Scale.Mod G q2) => have q34 := (fun (q25 : Tropic.Good q5 true true q2) =>
                                                                                                                have q32 := (Tropic.Step.prod_sign q5 q27 q2 (q27 * q2) rfl false true (Tropic.Step.pow_even q5 2 q27 30 rfl) q25 :);
                                                                                                                (Tropic.Step.prod_nz q5 q27 q2 (q27 * q2) (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q27 * q2)) q30 (Tropic.Step.cmp_z q5
                                                                                                                (Scale.v G) q2 q9 q1) (Tropic.Step.sign_zero _ _ q31 q32) :) :); have q36 := (fun (q19 : (¬Tropic.Cmp q5 q20 q2
                                                                                                                (q12 ^ 11) :)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 5)))
                                                                                                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 10)))
                                                                                                                (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q21 q22) :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q2 _
                                                                                                                (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 10 _ 4449 rfl rfl) _ _ q17 q2 _
                                                                                                                (Tropic.spot_intro q5 q14 3 q2 4449 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q23 :); (Tropic.Lin.finish q5 q14 true q2 true
                                                                                                                (Tropic.Pack.spot (Nat.pow 4449 3)) (Tropic.spot_intro q5 q14 3 q2 4449 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 10)) (Tropic.Pack.spot (Nat.pow 4449 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 4449 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 4449 10))))) q24 0 (@Tropic.checked q5 q14 _ 4449 rfl rfl) q34 :) :); have q38 := (fun
                                                                                                                (q18 : Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_z q5
                                                                                                                (Scale.v G) q2 q9 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 _ 10 rfl) q18) :); have q39 := (Tropic.Mag.ofPow _ _ _ _
                                                                                                                (Tropic.spot_intro q5 q14 4 q12 4449 rfl rfl) _ _ q17 _ rfl q38 :); have q66 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q39 :);
                                                                                                                have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q2 4449 rfl rfl) _ _ q17 (Classical.byContradiction q36)
                                                                                                                (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q79 := (fun
                                                                                                                (q77 : Tropic.Good q5 true true q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_z q5
                                                                                                                (Scale.v G) q2 q9 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 _ 10 rfl) (@Tropic.Step.sign_zero q5 q12
                                                                                                                (@trop_hnatCast _) q77)) :); have q81 := (fun (q72 : (¬Tropic.Cmp q5 q20 q12 (hnatCast base ^ 100) :)) =>
                                                                                                                have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 7)))
                                                                                                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q69 q72) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 13)))
                                                                                                                (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q73 q74) :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q12 _
                                                                                                                (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 13 _ 4449 rfl rfl) _ _ q69 q12 _
                                                                                                                (Tropic.spot_intro q5 q14 4 q12 4449 rfl rfl) (@Tropic.Op.subRow q5 q12 _))) _ q75 :); (Tropic.Lin.finish q5 q14 true q12 true
                                                                                                                (Tropic.Pack.spot (Nat.pow 4449 4)) (Tropic.spot_intro q5 q14 4 q12 4449 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4449 13)) (Tropic.Pack.spot (Nat.pow 4449 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 4449 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4449 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 4449 13))))) q76 0 (@Tropic.checked q5 q14 _ 4449 rfl rfl) q79 :) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro q5 q14 4 q12 4449 rfl rfl) _ _ q69 (Classical.byContradiction q81) q38 (Tropic.Mag.twoMark q5
                                                                                                                (Scale.v G)) :); have q83 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.times _ _ _ _ q82 11) :);
                                                                                                                have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q70 11) _ q83 :); have q86 := (fun
                                                                                                                (q59 : Tropic.Cmp q5 q20 q11 q9) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 4449 rfl rfl) _ _
                                                                                                                (Tropic.spot_intro q5 q14 1 q9 4449 rfl rfl) q59 q62 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                                                                                                have q64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 0 q11 4449 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q63)
                                                                                                                (@Tropic.checked q5 q14 _ 4449 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _
                                                                                                                (Tropic.spot_intro q5 q14 1 q9 4449 rfl rfl) (@And.right _ _ root_cmp) q48 q64 :);
                                                                                                                have q67 := (Tropic.Mag.times _ _ _ _ q65 1100 :); have q68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q16 1099) _
                                                                                                                (Tropic.Mag.plus _ _ _ _ q66 _ q67) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro q5 q14 1 q9 4449 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q2 4449 rfl rfl) q1 q10 _
                                                                                                                (Tropic.Mag.plus _ _ _ _ q68 _ q84) (@Tropic.checked q5 q14 _ 4449 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :) :);
                                                                                                                have q87 := (Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q5 q14 0 q11 4449 rfl rfl) _ _ q49
                                                                                                                (Tropic.Step.cost_ub _ _ q86) q62 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q88 := (Tropic.Mag.plus _ _ _ _ q16 _
                                                                                                                (Tropic.Mag.plus _ _ _ _ q58 _ q87) :); have q89 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                                                (Tropic.spot_intro q5 q14 0 q11 4449 rfl rfl) _ q88 (@Tropic.checked q5 q14 _ 4449 rfl rfl) :);
                                                                                                                have q90 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q5 q14 1 q9 4449 rfl rfl)
                                                                                                                (@And.right _ _ root_cmp) q48 q89 :); have q91 := (Tropic.Mag.times _ _ _ _ q90 1100 :); have q92 := (Tropic.Mag.plus _ _ _ _
                                                                                                                (Tropic.Mag.times _ _ _ _ q16 1099) _ (Tropic.Mag.plus _ _ _ _ q66 _ q91) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                (Tropic.spot_intro q5 q14 1 q9 4449 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q2 4449 rfl rfl) q1 q10 _
                                                                                                                (Tropic.Mag.plus _ _ _ _ q92 _ q84) q93 :); (Tropic.Mag.finish _ _ q94 :)
                                                                                                              exact Classical.byContradiction q95)),
      Scale.res_pow (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                         let q6 := Slack 700000000
                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))
                           (Tropic.Step.of_zero q5 q6 true q3)
                         let q9 := Tropic.Step.one q5
                         have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
                         have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) fun h => 2 }) 1 2 7 rfl rfl
                         have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) fun h => 2 }) 0 q9 7 rfl rfl
                         have q14 := Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ (Tropic.Op.castRow q5 2)
                         have q15 := Tropic.Lin.ofZero q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1) (Tropic.Pack.swap
                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q14)
                         have q17 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2)
                         have q19 := fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) 2 q9) => have q16 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q11) 2 :);
                           (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q16) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q17 :)
                         have q21 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q9) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                         have q23 := fun (q1 : ¬Scale.Mod G 2) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (Classical.byContradiction q19) (Tropic.Step.cmp_z q5 (Scale.v G) 2 q9 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                           have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q12 q1 q10 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                         exact Classical.byContradiction q23)), Scale.res_ofNat]
  have pos : 0 < G.res steps := by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Hy ℝ) := hnatCast steps
                                    let q3 := Scale.res G q2
                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                    let q7 := Tropic.Step.one q6
                                    let q9 := q2 - Scale.R.val q3
                                    let q11 : (Hy ℝ) := hnatCast cols
                                    let q12 := q11 ^ 11
                                    let q13 := Tropic.Step.cost q6 (Scale.v root)
                                    let q14 := Tropic.Step.cost q6 (hnatCast base)
                                    let q15 : (Hy ℝ) := hnatCast base ^ 100
                                    have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q17 := Slack 700000000
                                    let q18 : (Tropic.Basis q6) := { base := 4453, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.v root) fun h =>
                                                                       q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => hnatCast base) fun h => q2) (Tropic.fork q6 6 (fun h => q11) (Tropic.fork q6 7 (fun h => q12) fun h => q15))))
                                                                       (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v root)) (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q17)
                                      fun h => q17)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 (hnatCast base) q17) fun h => q9) (Tropic.fork q6 15 (fun h => Scale.R.val q3) (Tropic.fork q6 16 (fun h =>
                                      Tropic.Op.sub q6 q2 q12) fun h => Tropic.Op.sub q6 q11 q15)))) }
                                    have q19 := Tropic.spot_intro q6 q18 15 (Scale.R.val q3) 4453 rfl rfl
                                    have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 14 q9 4453 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q6 q18 5 q2 4453 rfl rfl) (Tropic.Op.subRow q6 q2 (Scale.R.val q3))
                                    have q21 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 16 _ 4453 rfl rfl) q12 _ (@Tropic.spot_intro q6 q18 7 q12 4453 rfl rfl) q2 _
                                      (Tropic.spot_intro q6 q18 5 q2 4453 rfl rfl) (@Tropic.Op.subRow q6 q2 q12))
                                    have q22 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                    have q29 := Tropic.spot_intro q6 q18 16 (Tropic.Op.sub q6 q2 q12) 4453 rfl rfl
                                    have q30 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q12) steps_cast)
                                    let q34 := Tropic.Step.two q6
                                    have q35 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 17 _ 4453 rfl rfl) q15 _
                                      (Tropic.spot_intro q6 q18 8 q15 4453 rfl rfl) q11 _ (@Tropic.spot_intro q6 q18 6 q11 4453 rfl rfl) (@Tropic.Op.subRow q6 q11 q15)))
                                    have q37 := Tropic.spot_intro q6 q18 17 (Tropic.Op.sub q6 q11 q15) 4453 rfl rfl
                                    have q38 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q11 q15) cols_cast)
                                    have q42 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 13 _ 4453 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 12 q17 4453 rfl rfl) _ _
                                      (@Tropic.spot_intro q6 q18 4 _ 4453 rfl rfl) (@Tropic.Op.subRow q6 _ q17)))
                                    have q43 := Tropic.spot_intro q6 q18 4 (hnatCast base) 4453 rfl rfl
                                    have q44 := Tropic.spot_intro q6 q18 13 (Tropic.Op.sub q6 (hnatCast base) q17) 4453 rfl rfl
                                    have q45 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q17) base_cast)
                                    have q48 := fun (q41 : ¬Tropic.Cmp q6 q34 q17 (hnatCast base)) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 4)))
                                      (Tropic.Lin.ofSmall _ _ true _ true _ _ q43 q41) (Tropic.Pack.spot (Nat.pow 4453 13)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q44 q45) :);
                                      (Tropic.Lin.finish q6 q18 true q17 true (Tropic.Pack.spot (Nat.pow 4453 12)) (Tropic.spot_intro q6 q18 12 q17 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 4453 13)) (Tropic.Pack.spot (Nat.pow 4453 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 4453 4))) (Tropic.Pack.spot (Nat.pow 4453 13)))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q46) 0 (@Tropic.checked q6 q18 _ 4453 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q17) (@And.left _ _
                                      (@Slack_growth _))) :)
                                    have q51 := fun (q49 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q17) (@And.left _ _ (@Slack_growth _))
                                      (Tropic.Step.of_zero q6 q17 true q49)
                                    have q53 := fun (q40 : Tropic.Good q6 true true q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q15 99 rfl)
                                      (@Tropic.Step.sign_zero q6 q15 (@Tropic.Step.pow_even q6 _ q15 50 rfl) q40))
                                    have q55 := fun (q33 : ¬Tropic.Cmp q6 q34 q15 q11) => have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 6 q11 4453 rfl rfl) q33 :); have q39 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 6))) q36 (Tropic.Pack.spot (Nat.pow 4453 17)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q37 q38) :);
                                      (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 4453 8)) (Tropic.spot_intro q6 q18 8 q15 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 4453 17)) (Tropic.Pack.spot (Nat.pow 4453 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 4453 6))) (Tropic.Pack.spot (Nat.pow 4453 17)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q39) 0 (@Tropic.checked q6 q18 _ 4453 rfl rfl) q53 :)
                                    have q58 := fun (q56 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q15 99 rfl) q56)
                                    have q59 := Iff.mpr (Tropic.Step.pow_odd q6 q11 q12 5 rfl false) (trop_hnatCast cols)
                                    have q62 := fun (q32 : Tropic.Good q6 true true q12) => have q60 := (@Iff.mp (Tropic.Good q6 false false q12) (Tropic.Good q6 false false q11) (Tropic.Step.pow_zero_link q6 q11 q12 10 rfl)
                                      (Tropic.Step.sign_zero _ _ q59 q32) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q58 q60 :)
                                    have q68 := fun (q66 : Tropic.Good q6 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q58 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q6 q11 q12 10 rfl) q66)
                                    have q69 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl)
                                    have q70 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q69)
                                    have q71 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q18 3 q14 4453 rfl rfl)
                                    have q72 := Tropic.Mag.plus _ _ _ _ q70 _ (Tropic.Mag.times _ _ _ _ q71 1100)
                                    have q75 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q17 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                    have q76 := Tropic.Step.cmp_link q6 (Scale.v root) q17 q7 (@And.right _ _ (@SlackS_cmp _)) q51
                                    have q77 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q69)
                                    have q82 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ q69
                                    have q84 := fun (q74 : Tropic.Cmp q6 q34 (Tropic.Step.cost q6 q17) q7) => have q78 := (Tropic.Mag.plus _ _ _ _ q77 _ (@Tropic.Mag.weak q6 q18 _ q34 _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) q7 _
                                      (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) q74 (@Tropic.Step.cmp_link q6 q34 q17 _ (@Tropic.Step.cost_lb q6 q17) q51) (@Tropic.Mag.twoMark q6 _)) :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _
                                      (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) _ q78 (@Tropic.checked q6 q18 _ 4453 rfl rfl) :); have q80 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) q79 :);
                                      have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.weak q6 q18 _ q34 q17 _ (Tropic.spot_intro q6 q18 12 q17 4453 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl)
                                      (@Tropic.Step.cost_lb q6 q17) q51 (@Tropic.Mag.twoMark q6 _)) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) _ _
                                      (Tropic.spot_intro q6 q18 12 q17 4453 rfl rfl) q75 q76 _ (Tropic.Mag.plus _ _ _ _ q82 _ q81) (@Tropic.checked q6 q18 _ 4453 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :)
                                    have q85 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q69)
                                    have q88 := fun (q86 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q86)
                                    have q98 := fun (q73 : Tropic.Cmp q6 q34 q14 q7) => have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q14 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) q73 q88
                                      (Tropic.Mag.rootMark q6 q34) :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q14 4453 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q85 _ q89)
                                      (@Tropic.checked q6 q18 _ 4453 rfl rfl) :); have q91 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q14 4453 rfl rfl) q90 :); have q92 := (Tropic.Mag.plus _ _ _ _
                                      (@Tropic.Mag.weak q6 q18 q34 q34 _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) q17 _ (Tropic.spot_intro q6 q18 12 q17 4453 rfl rfl) (@Tropic.Step.cost_ub q6 q17 q84)
                                      (@Tropic.Step.cmp_link q6 q34 q17 _ (@Tropic.Step.cost_lb q6 q17) q51) (@Tropic.Mag.rootMark q6 q34)) _ q91 :); have q93 := (Tropic.Mag.plus _ _ _ _ q92 _ (@Tropic.Mag.plus q6 q18 q34 _
                                      (@Tropic.Mag.weak q6 q18 q34 q34 _ _ q43 q14 _ (Tropic.spot_intro q6 q18 3 q14 4453 rfl rfl) (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_link q6 q34 q17 _ (Classical.byContradiction q48) q51)
                                      (Tropic.Mag.rootMark q6 q34)) _ (@Tropic.Mag.weak q6 q18 q34 q34 q17 _ (Tropic.spot_intro q6 q18 12 q17 4453 rfl rfl) _ _ q43 (Classical.byContradiction q48) q51 (Tropic.Mag.rootMark q6 q34))) :);
                                      have q94 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) _ q93 (@Tropic.checked q6 q18 _ 4453 rfl rfl) :); have q95 := (Tropic.Mag.marked _ _ _ _ _
                                      (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) q94 :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q69) _ q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) q84 q76 _ q96 (@Tropic.checked q6 q18 _ 4453 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :)
                                    have q99 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q18 3 q14 4453 rfl rfl) _ _ q43 (Tropic.Step.cost_ub _ _ q98) q88 (Tropic.Mag.twoMark q6 (Scale.v G))
                                    have q100 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q18 _ (@Tropic.Mag.ofPow q6 q18 q11 _ (Tropic.spot_intro q6 q18 6 q11 4453 rfl rfl) q12 _
                                      (@Tropic.spot_intro q6 q18 7 q12 4453 rfl rfl) 11 rfl (@Tropic.Step.cmp_link q6 q34 q15 q11 (Classical.byContradiction q55) q58)))
                                    have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q99 1100) _ q100
                                    have q102 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q18 _ (@Tropic.Mag.ofPow q6 q18 _ _ q43 q15 _ (Tropic.spot_intro q6 q18 8 q15 4453 rfl rfl) 100 rfl
                                      (@Tropic.Step.cmp_link q6 q34 q17 _ (Classical.byContradiction q48) q51)))
                                    have q103 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q102 11) _ (@Tropic.Mag.times q6 q18 _ _ (@Tropic.Mag.weak q6 q18 _ q34 q15 _ (Tropic.spot_intro q6 q18 8 q15 4453 rfl rfl) q11 _
                                      (Tropic.spot_intro q6 q18 6 q11 4453 rfl rfl) (Classical.byContradiction q55) q58 (Tropic.Mag.twoMark q6 (Scale.v G))) 11)
                                    have q108 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 16)) (Tropic.Pack.spot (Nat.pow 4453 7)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5))) (Tropic.Pack.spot (Nat.pow 4453 16)))) (Tropic.Pack.swap
                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7))) 1))) 4453 rfl rfl
                                    have q110 := fun (q104 : ¬Tropic.Cmp q6 q34 q12 q2) => have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 5 q2 4453 rfl rfl) q104 :); have q106 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5))) q105 (Tropic.Pack.spot (Nat.pow 4453 16)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q29 q30) :); have q107 := (Tropic.Lin.plus _ _ _ _ _
                                      (@Tropic.Lin.ofZero q6 q18 _ q12 _ q21) _ q106 :); (Tropic.Lin.finish q6 q18 true q12 true (Tropic.Pack.spot (Nat.pow 4453 7)) (Tropic.spot_intro q6 q18 7 q12 4453 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 16)) (Tropic.Pack.spot (Nat.pow 4453 7))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 4453 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5))) (Tropic.Pack.spot
                                                                                            (Nat.pow 4453 16)))) q107 0 q108 q62 :)
                                    have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 7 q12 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q2 4453 rfl rfl) (Classical.byContradiction q110) q68 (Tropic.Mag.twoMark q6
                                      (Scale.v G))
                                    have q116 := fun (q113 : Tropic.Good q6 true true q2) => have q114 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast steps) q113 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q68 q114 :)
                                    have q121 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 14)) (Tropic.Pack.spot (Nat.pow 4453 15))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 4453 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 14))))) (Tropic.Pack.swap
                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5))) 1))) 4453 rfl rfl
                                    have q124 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q68
                                    have q132 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q51
                                    have q133 := Tropic.spot_intro q6 q18 2 (Scale.v root) 4453 rfl rfl
                                    have q135 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 9 _ 4453 rfl rfl) q7 _ (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) 1 2
                                      (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 10 _ 4453 rfl rfl) _ _ q133 _ _ (@Tropic.spot_intro q6 q18 9 _ 4453 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                    have q136 := Tropic.spot_intro q6 q18 10 (Tropic.Op.sub q6 2 (Scale.v root)) 4453 rfl rfl
                                    have q137 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v root))) (Tropic.Op.leSub q6 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                    have q140 := fun (q134 : ¬Tropic.Promo q6 true q7 (Scale.v root)) => have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 2)))
                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q133 q134) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 10))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q136 q137) :);
                                      (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 4453 1)) (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 4453 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4453 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 10))
                                         (Tropic.Pack.spot (Nat.pow 4453 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 2))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 4453 10))))) (Tropic.Lin.plus _ _ _ _ _ q135 _ q138) 1 (@Tropic.checked q6 q18 _ 4453 rfl rfl) (Tropic.Step.pos_one q6) :)
                                    have q141 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q140)
                                    have q142 := Tropic.Mag.weak _ _ _ _ _ _ q133 _ _ (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) u (Tropic.Step.cmp_link _ q34 _ _ q141 q76) (Tropic.Mag.rootMark q6 (Scale.v G))
                                    have q146 := fun (q144 : Tropic.Good q6 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q144)
                                    have q155 := fun (q143 : Tropic.Cmp q6 q34 q13 q7) => have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) q143 q146
                                      (Tropic.Mag.rootMark q6 q34) :); have q148 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 4453 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q85 _ q147)
                                      (@Tropic.checked q6 q18 _ 4453 rfl rfl) :); have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 12 q17 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) (@And.right _ _
                                      (@SlackS_cmp _)) q51 q148 :); have q150 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q18 q34 q34 _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) q17 _
                                      (Tropic.spot_intro q6 q18 12 q17 4453 rfl rfl) (@Tropic.Step.cost_ub q6 q17 q84) (@Tropic.Step.cmp_link q6 q34 q17 _ (@Tropic.Step.cost_lb q6 q17) q51) (Tropic.Mag.rootMark q6 q34)) _ q149 :);
                                      have q151 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q85 _ q150) (@Tropic.checked q6 q18 _ 4453 rfl rfl) :);
                                      have q152 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) q151 :); have q153 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q69) _ q152 :);
                                      have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 11 _ 4453 rfl rfl) q84 q76 _ q153 (@Tropic.checked q6 q18 _ 4453 rfl rfl) :);
                                      (Tropic.Mag.finish _ _ q154 :)
                                    have q156 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q6 q18 0 q13 4453 rfl rfl) _ _ q133 (Tropic.Step.cost_ub _ _ q155) q146 (Tropic.Mag.twoMark q6 (Scale.v G))
                                    have q157 := Tropic.Mag.plus _ _ _ _ q70 _ (Tropic.Mag.plus _ _ _ _ q142 _ q156)
                                    have q158 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 4453 rfl rfl) _ q157 (@Tropic.checked q6 q18 _ 4453 rfl rfl)
                                    have q159 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q6 q18 1 q7 4453 rfl rfl) (@And.right _ _ root_cmp) q132 q158
                                    have q160 := Tropic.Mag.plus _ _ _ _ q70 _ (Tropic.Mag.plus _ _ _ _ q99 _ q159)
                                    have q161 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q14 4453 rfl rfl) _ q160 (@Tropic.checked q6 q18 _ 4453 rfl rfl)
                                    have q162 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q18 3 q14 4453 rfl rfl) q161
                                    have q163 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q162 1100) _ (@Tropic.Mag.times q6 q18 _ _ (@Tropic.Mag.weak q6 q18 _ q34 _ _ q43 q14 _ (Tropic.spot_intro q6 q18 3 q14 4453 rfl rfl)
                                      (@Tropic.Step.cost_lb q6 _) q132 (Tropic.Mag.twoMark q6 (Scale.v G))) 1100)
                                    have q164 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q69
                                    have q165 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q58
                                    have q166 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q18 6 q11 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q18 7 q12 4453 rfl rfl) _ rfl q165
                                    have q167 := Tropic.Mag.ofPow _ _ _ _ q43 _ _ (Tropic.spot_intro q6 q18 8 q15 4453 rfl rfl) _ rfl q132
                                    have q168 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q167) 11
                                    have q169 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q166
                                    have q172 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q12) steps_cast)
                                    have q176 := fun (q170 : ¬Tropic.Cmp q6 q34 q2 q12) => have q171 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 7 q12 4453 rfl rfl) q170 :); have q173 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7))) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 16))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q29 q172) :);
                                      have q174 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q2 _ (@Tropic.Lin.radd q6 q18 _ _ q29 q12 _ (Tropic.spot_intro q6 q18 7 q12 4453 rfl rfl) q2 _
                                      (Tropic.spot_intro q6 q18 5 q2 4453 rfl rfl) (@Tropic.Op.subRow q6 q2 q12))) _ q173 :);
                                      (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 4453 5)) (Tropic.spot_intro q6 q18 5 q2 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 4453 16)) (Tropic.Pack.spot (Nat.pow 4453 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 16))))) q174 0 (@Tropic.checked q6 q18 _ 4453 rfl rfl) q116 :)
                                    have q177 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q18 7 q12 4453 rfl rfl) (Classical.byContradiction q176) q124 (Tropic.Mag.twoMark q6
                                      (Scale.v G))
                                    have q180 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q11 q15) cols_cast)
                                    have q187 := fun (q183 : Tropic.Good q6 true true q11) => have q184 := (Iff.mpr (Tropic.Step.pow_odd q6 q11 q12 5 rfl true) q183 :); have q185 := (@Iff.mp (Tropic.Good q6 false false q12)
                                      (Tropic.Good q6 false false q11) (Tropic.Step.pow_zero_link q6 q11 q12 10 rfl) (Tropic.Step.sign_zero _ _ q59 q184) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q58 q185 :)
                                    have q189 := fun (q178 : ¬Tropic.Cmp q6 q34 q11 q15) => have q179 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 8 q15 4453 rfl rfl) q178 :); have q181 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 8))) q179 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q37 q180) :);
                                      have q182 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q11 _ (@Tropic.Lin.radd q6 q18 _ _ q37 q15 _ (Tropic.spot_intro q6 q18 8 q15 4453 rfl rfl) q11 _
                                      (Tropic.spot_intro q6 q18 6 q11 4453 rfl rfl) (@Tropic.Op.subRow q6 q11 q15))) _ q181 :);
                                      (Tropic.Lin.finish q6 q18 true q11 true (Tropic.Pack.spot (Nat.pow 4453 6)) (Tropic.spot_intro q6 q18 6 q11 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 4453 17)) (Tropic.Pack.spot (Nat.pow 4453 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 8)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 17))))) q182 0 (@Tropic.checked q6 q18 _ 4453 rfl rfl) q187 :)
                                    have q190 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 6 q11 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q15 4453 rfl rfl) (Classical.byContradiction q189) q165 (Tropic.Mag.twoMark q6
                                      (Scale.v G))
                                    have q191 := Tropic.Mag.plus _ _ _ _ q177 _ (Tropic.Mag.times _ _ _ _ q190 11)
                                    have q192 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q169 _ q168) _ q191
                                    have q193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q164 _ q163) _ q192
                                    have q195 := fun (q1 : ¬0 < q3) => have q25 := (fun (q23 : ¬Tropic.Good q6 true true (Scale.R.val q3)) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ q3) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ _) q23)) :);
                                      have q26 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q19 (Classical.byContradiction q25) :); have q27 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 15))) q26 :);
                                      have q64 := (fun (q10 : ¬Tropic.Promo q6 true q12 q9) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q18 14 q9 4453 rfl rfl) q10 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 14))) q28 (Tropic.Pack.spot (Nat.pow 4453 16)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q29 q30) :); (Tropic.Lin.finish q6 q18 true q12 true (Tropic.Pack.spot
                                      (Nat.pow 4453 7)) (@Tropic.spot_intro q6 _ 7 q12 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 14))
                                      (Tropic.Pack.spot (Nat.pow 4453 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 16)) (Tropic.Pack.spot
                                      (Nat.pow 4453 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 4453 14))) (Tropic.Pack.spot (Nat.pow 4453 16)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q6 q18 _ 4453 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _
                                      (Classical.byContradiction q64) :); have q117 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 (Classical.byContradiction q25) :); have q123 := (fun (q112 : ¬Tropic.Cmp q6 q34 q2 q9) =>
                                      have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 14 q9 4453 rfl rfl) q112 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 4453 15))) q117 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 14))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q18 _ q2 _ q20) _ q119 :);
                                      (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 4453 5)) (Tropic.spot_intro q6 q18 5 q2 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 4453 14)) (Tropic.Pack.spot (Nat.pow 4453 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 15)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 14))))) q120 0 q121 q116 :) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 4453 rfl rfl) _ _
                                      (Tropic.spot_intro q6 q18 14 q9 4453 rfl rfl) (Classical.byContradiction q123) q124 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q126 := (Tropic.Mag.plus _ _ _ _ q103 _
                                      (Tropic.Mag.plus _ _ _ _ q111 _ q125) :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q72 _ q101) _ q126 :); have q129 := (fun (q8 : ¬Tropic.Cmp q6 (Scale.v G) q7 q9) =>
                                      have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q9 4453 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 1 q7 4453 rfl rfl) q8 (Tropic.Step.cmp_link _ q34 _ _ q65 q68) _ q127
                                      (@Tropic.checked q6 q18 _ 4453 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :) :); have q131 := (fun (q4 : Tropic.Cmp q6 (Scale.v G) q2 q7) => @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q9) (@Iff.refl _)
                                      (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q4) (Classical.byContradiction q129) :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 4453 rfl rfl) _ _
                                      (@Tropic.spot_intro _ _ 5 q2 4453 rfl rfl) q131 q76 _ q193 (@Tropic.checked q6 q18 _ 4453 rfl rfl) :); (Tropic.Mag.finish _ _ q194 :)
                                    exact Classical.byContradiction q195)
  field_simp
  linarith only [e,pos]

theorem root_le_ledger : root ≤ ledgerD := by unfold ledgerD; (set_option backward.isDefEq.respectTransparency false in
                                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                               let q5 := Slack 700000000
                                                               have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                 (@Slack_growth _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                               have q8 := Tropic.Step.cmp_link q4 (Scale.v root) q5 (Tropic.Step.one q4) (@And.right _ _ (@SlackS_cmp _)) q7
                                                               have q9 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
                                                               have q10 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q9)
                                                               let q11 := Slack 0
                                                               have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q11) (Tropic.fork q4 2 (fun h => Q 510000000)
                                                                 (Tropic.fork q4 3 (fun h => Scale.v root) fun h => Tropic.Op.sub q4 q11 (Q 510000000))) }) 2 (Q 510000000) 7 rfl rfl
                                                               have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q11) (Tropic.fork q4 2 (fun h => Q 510000000)
                                                                 (Tropic.fork q4 3 (fun h => Scale.v root) fun h => Tropic.Op.sub q4 q11 (Q 510000000))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                               have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v (QS 510000000)))
                                                               have q15 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (And.right (QS_cmp 510000000)) (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rightMark _ _ _ _ q14)
                                                               have q17 := And.right (And.right (And.right (Slack_growth 0)))
                                                               have q18 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q11 (Q 510000000))) (Tropic.Op.eqSub q4 q11 (Q 510000000)) q17
                                                               have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q11) (Tropic.fork q4 2 (fun h => Q 510000000)
                                                                 (Tropic.fork q4 3 (fun h => Scale.v root) fun h => Tropic.Op.sub q4 q11 (Q 510000000))) }) 4 (Tropic.Op.sub q4 q11 (Q 510000000)) 7 rfl rfl
                                                               have q20 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q19 (Tropic.Step.of_zero _ _ true q18)
                                                               have q24 := fun (q16 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q11 (Q 510000000)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                 (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) q20 :); have q22 := (Tropic.Lin.plus _ _ _ _ _
                                                                 (@Tropic.Lin.ofZero q4 _ _ q11 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) _ _ q12 q11 _ (@Tropic.spot_intro q4 _ 1 q11 7 rfl rfl)
                                                                 (@Tropic.Op.subRow q4 q11 _))) _ q21 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q11)
                                                                                                                                     (Tropic.fork q4 2 (fun h => Q 510000000) (Tropic.fork q4 3 (fun h => Scale.v root) fun h =>
                                                                                                             Tropic.Op.sub q4 q11 (Q 510000000))) }) true q11 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 q11 7 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))))) q22 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (@Iff.mp _ _
                                                                 (@Tropic.Op.ltNot q4 _ q11) (@And.left _ _ (Slack_growth 0))) :)
                                                               have q25 := @Nat.le_of_ble_eq_true (Nat.succ 0) 700000000 rfl
                                                               have q26 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q11 (Tropic.Step.one q4)) (@Iff.refl _) (Slack_gap q25)
                                                               have q27 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q11) (Tropic.fork q4 2 (fun h => Q 510000000)
                                                                 (Tropic.fork q4 3 (fun h => Scale.v root) fun h => Tropic.Op.sub q4 q11 (Q 510000000))) }) 1 q11 7 rfl rfl
                                                               have q28 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v (QS 510000000)))
                                                               have q29 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q12 (Classical.byContradiction q24) (Tropic.Step.cmp_z _ _ _ _ q26) q28
                                                               have q30 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => q11) (Tropic.fork q4 2 (fun h => Q 510000000)
                                                                 (Tropic.fork q4 3 (fun h => Scale.v root) fun h => Tropic.Op.sub q4 q11 (Q 510000000))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                               have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q27 q26 q8 _ (Tropic.Mag.plus _ _ _ _ q15 _ q29) q30
                                                               have q34 := fun (q1 : ¬root ≤ QS 510000000) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q8 _
                                                                 (@Tropic.Mag.weak q4 _ _ q5 _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) _ _ q13 (@And.left _ _ (@SlackS_cmp _)) (@Tropic.Step.cmp_z q4 _ _ _ q1)
                                                                 (@Tropic.Mag.leftMark q4 _ q5 _ q14)) (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q32) :)
                                                               exact Classical.byContradiction q34)

set_option maxHeartbeats 4000000 in
theorem charge (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V)
    (f : File) :
    ∃ (X : Vertex → V.Flag) (r : G.R), Charge f X r := by
  obtain ⟨dim,_,c,m,big,fail⟩ := np
  have u := root_le_ledger.trans coarse
  have : Breeze G := ⟨u⟩
  let i : Col := Classical.ofNonempty
  obtain ⟨g,e⟩ := (gen_legal i f).internal
  obtain ⟨X,lx,wx,var,edge⟩ := power_law c fail dim go (room c big) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                         let q4 := Q 509999999
                                                                         let q5 := Slack 700000000
                                                                         let q6 := Tropic.Step.one q3
                                                                         have q7 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                         have q10 := fun (q8 : Tropic.Good q3 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q5) (@And.left _ _
                                                                           (@Slack_growth _)) (Tropic.Step.of_zero q3 q5 true q8)
                                                                         have q11 := Tropic.Step.cmp_link q3 (Scale.v root) q5 q6 (@And.right _ _ (@SlackS_cmp _)) q10
                                                                         let q12 : (Hy ℝ) := hnatCast cols ^ 11
                                                                         let q13 : (Hy ℝ) := hnatCast base ^ 100
                                                                         let q14 : (Tropic.Basis q3) := { base := 6647, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q5) (Tropic.fork q3 2 (fun h =>
                                                                                                            hnatCast cols) (Tropic.fork q3 3 (fun h => q12) fun h => hnatCast base))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => q13)
                                                                           (Tropic.fork q3 6 (fun h => Tropic.Op.sub q3 (hnatCast cols) q13) fun h => Tropic.Op.sub q3 (hnatCast base) q5)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q6
                                                                           (hnatCast steps)) (Tropic.fork q3 9 (fun h => hnatCast steps) fun h => Tropic.Op.sub q3 (hnatCast steps) q12))) }
                                                                         have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q14 0 q6 6647 rfl rfl)
                                                                         have q16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q4 _ q15) 1099
                                                                         have q17 := Tropic.spot_intro q3 q14 2 (hnatCast cols) 6647 rfl rfl
                                                                         let q19 := Tropic.Step.two q3
                                                                         have q20 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 6 _ 6647 rfl rfl) q13 _
                                                                           (Tropic.spot_intro q3 q14 5 q13 6647 rfl rfl) _ _ q17 (@Tropic.Op.subRow q3 _ q13)))
                                                                         have q21 := Tropic.spot_intro q3 q14 6 (Tropic.Op.sub q3 (hnatCast cols) q13) 6647 rfl rfl
                                                                         have q22 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q13) cols_cast)
                                                                         have q26 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 7 _ 6647 rfl rfl) q5 _
                                                                           (Tropic.spot_intro q3 q14 1 q5 6647 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 4 _ 6647 rfl rfl) (@Tropic.Op.subRow q3 _ q5)))
                                                                         have q27 := Tropic.spot_intro q3 q14 4 (hnatCast base) 6647 rfl rfl
                                                                         have q28 := Tropic.spot_intro q3 q14 7 (Tropic.Op.sub q3 (hnatCast base) q5) 6647 rfl rfl
                                                                         have q29 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q5) base_cast)
                                                                         have q32 := fun (q25 : ¬Tropic.Cmp q3 q19 q5 (hnatCast base)) => have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6647 4)))
                                                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q27 q25) (Tropic.Pack.spot (Nat.pow 6647 7)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q28 q29) :);
                                                                           (Tropic.Lin.finish q3 q14 true q5 true (Tropic.Pack.spot (Nat.pow 6647 1)) (Tropic.spot_intro q3 q14 1 q5 6647 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6647 7)) (Tropic.Pack.spot (Nat.pow 6647 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 6647 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6647 4))) (Tropic.Pack.spot (Nat.pow 6647 7))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0 (@Tropic.checked q3 q14 _ 6647 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q5) (@And.left _ _
                                                                           (@Slack_growth _))) :)
                                                                         have q34 := fun (q24 : Tropic.Good q3 true true q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q10 (@Iff.mp _ _
                                                                           (@Tropic.Step.pow_zero_link q3 _ q13 99 rfl) (@Tropic.Step.sign_zero q3 q13 (@Tropic.Step.pow_even q3 _ q13 50 rfl) q24))
                                                                         have q36 := fun (q18 : ¬Tropic.Cmp q3 q19 q13 (hnatCast cols)) => have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6647 2)))
                                                                           (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q18) (Tropic.Pack.spot (Nat.pow 6647 6)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q21 q22) :);
                                                                           (Tropic.Lin.finish q3 q14 true q13 true (Tropic.Pack.spot (Nat.pow 6647 5)) (Tropic.spot_intro q3 q14 5 q13 6647 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6647 6)) (Tropic.Pack.spot (Nat.pow 6647 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 6647 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6647 2))) (Tropic.Pack.spot (Nat.pow 6647 6))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0 (@Tropic.checked q3 q14 _ 6647 rfl rfl) q34 :)
                                                                         have q39 := fun (q37 : Tropic.Good q3 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q10 (@Iff.mp _ _
                                                                           (@Tropic.Step.pow_zero_link q3 _ q13 99 rfl) q37)
                                                                         have q40 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39
                                                                         have q41 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ (Tropic.spot_intro q3 q14 3 q12 6647 rfl rfl) _ rfl q40
                                                                         have q42 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q41)
                                                                         have q43 := Tropic.Mag.ofUnit _ _ q4 _ (@Tropic.Mag.negUnit q3 q14 _ (@Tropic.Mag.ofPow q3 q14 _ _ q27 q13 _ (Tropic.spot_intro q3 q14 5 q13 6647 rfl rfl) 100 rfl
                                                                           (@Tropic.Step.cmp_link q3 q19 q5 _ (Classical.byContradiction q32) q10)))
                                                                         have q44 := Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.times _ _ _ _ q43 11)
                                                                         have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q3 q14 q4 _ (@Tropic.Mag.strong q3 q14 q4 q4 q6 _ (Tropic.spot_intro q3 q14 0 q6 6647 rfl rfl) q5 _
                                                                           (Tropic.spot_intro q3 q14 1 q5 6647 rfl rfl) q7 q11) 1099) _ (@Tropic.Mag.times q3 q14 q4 _ (@Tropic.Mag.weak q3 q14 q4 q19 q5 _
                                                                           (Tropic.spot_intro q3 q14 1 q5 6647 rfl rfl) _ _ q27 (Classical.byContradiction q32) q10 (@Tropic.Mag.twoMark q3 q4)) 1100)
                                                                         have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 8 _ 6647 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q3 q14 9 _ 6647 rfl rfl) q6 _ (Tropic.spot_intro q3 q14 0 q6 6647 rfl rfl) (@Tropic.Op.subRow q3 q6 _))) _ (@Tropic.Lin.rzNeg q3 q14 _
                                                                           (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 10 _ 6647 rfl rfl) q12 _ (Tropic.spot_intro q3 q14 3 q12 6647 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q3 q14 9 _ 6647 rfl rfl) (@Tropic.Op.subRow q3 _ q12)))
                                                                         have q54 := Tropic.spot_intro q3 q14 10 (Tropic.Op.sub q3 (hnatCast steps) q12) 6647 rfl rfl
                                                                         have q55 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q12) steps_cast)
                                                                         have q58 := Tropic.Step.pow_zero_link q3 (hnatCast cols) q12 10 rfl
                                                                         have q59 := Tropic.Step.pow_odd q3 (hnatCast cols) q12 5 rfl false
                                                                         have q63 := fun (q57 : Tropic.Good q3 true true q12) => have q60 := (Tropic.Step.sign_zero _ _ (Iff.mpr q59 (trop_hnatCast cols)) q57 :); have q61 := (@Iff.mp
                                                                           (Tropic.Good q3 false false q12) (Tropic.Good q3 false false (hnatCast cols)) q58 q60 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 q61 :)
                                                                         have q68 := fun (q66 : Tropic.Good q3 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q39 (@Iff.mp _ _ q58 q66)
                                                                         have q73 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 1 (hnatCast steps))) => have q52 := (fun (q50 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q6
                                                                           (hnatCast steps))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q6 _) (@Tropic.Step.sign_cover q3 _ q50)) :); have q53 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                                           (@Tropic.spot_intro q3 q14 8 _ 6647 rfl rfl) (Classical.byContradiction q52) :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6647 8)) q53
                                                                           (Tropic.Pack.spot (Nat.pow 6647 10)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q54 q55) :); have q65 := (fun (q46 : ¬Tropic.Cmp q3 q19 q12 q6) =>
                                                                           have q48 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q3 q14 0 q6 6647 rfl rfl) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
                                                                           (Tropic.Lin.ofZero _ _ true q12 _ q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6647 0))) q48 :); (Tropic.Lin.finish q3 q14 true q12 true (Tropic.Pack.spot
                                                                           (Nat.pow 6647 3)) (Tropic.spot_intro q3 q14 3 q12 6647 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6647 8)) (Tropic.Pack.spot (Nat.pow 6647 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6647 0))))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6647 10)) (Tropic.Pack.spot (Nat.pow 6647 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 6647 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6647 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6647 8)) (Tropic.Pack.spot
                                                                           (Nat.pow 6647 10)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q56) 0 (@Tropic.checked q3 q14 _ 6647 rfl rfl) q63 :) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                           (Tropic.spot_intro q3 q14 3 q12 6647 rfl rfl) _ _ (Tropic.spot_intro q3 q14 0 q6 6647 rfl rfl) (Classical.byContradiction q65) q68 (Tropic.Mag.twoMark q3 q4) :);
                                                                           have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q3 q14 q4 _ (@Tropic.Mag.weak q3 q14 q4 q19 q13 _ (Tropic.spot_intro q3 q14 5 q13 6647 rfl rfl) _ _ q17
                                                                           (Classical.byContradiction q36) q39 (@Tropic.Mag.twoMark q3 q4)) 11) _ q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q44) _
                                                                           (Tropic.Mag.plus _ _ _ _ q45 _ q70) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 6647 rfl rfl) _ _
                                                                           (@Tropic.spot_intro _ _ 1 _ 6647 rfl rfl) q7 q11 _ q71 (@Tropic.checked q3 q14 _ 6647 rfl rfl) :); (Tropic.Mag.finish _ _ q72 :)
                                                                         exact Classical.byContradiction q73))
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 : (Hy ℝ) := hnatCast steps
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := Slack 700000000
         have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q6 true q3)
         let q9 := Tropic.Step.one q5
         have q10 := Tropic.Step.cmp_link q5 (Scale.v root) q6 q9 (@And.right _ _ (@SlackS_cmp _)) q8
         let q11 := Tropic.Step.cost q5 (Scale.v ledgerD)
         let q12 : (Hy ℝ) := hnatCast cols
         let q13 := Q 510000000
         let q14 : (Hy ℝ) := hnatCast base
         have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q16 := Slack 0
         let q17 : (Tropic.Basis q5) := { base := 8849, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v ledgerD) fun h => q2)) (Tropic.fork q5 5
                                            (Tropic.fork q5 4 (fun h => q12) fun h => q12 ^ 11) (Tropic.fork q5 6 (fun h => q13) (Tropic.fork q5 7 (fun h => q14) fun h => q14 ^ 100)))) (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9
           (fun h => q6) fun h => 2) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 2 (Scale.v ledgerD)) fun h => Tropic.Op.sub q5 q2 (q12 ^ 11))) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => Tropic.Op.sub q5 q14 q6) fun h => q16)
           (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 q16 q13) fun h => Tropic.Op.sub q5 q12 (q14 ^ 100))))) }
         have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl)
         have q19 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q18)
         have q20 := Tropic.spot_intro q5 q17 5 (q12 ^ 11 :) 8849 rfl rfl
         let q23 := Tropic.Step.two q5
         have q24 := Tropic.spot_intro q5 q17 12 (Tropic.Op.sub q5 q2 (q12 ^ 11) :) 8849 rfl rfl
         have q25 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) steps_cast)
         have q36 := Tropic.Mag.times _ _ _ _ q19 1099
         have q38 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
         have q39 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999999) q13 q9) (@Iff.refl _) (Q_gap q38)
         have q40 := Tropic.spot_intro q5 q17 2 (Scale.v ledgerD) 8849 rfl rfl
         have q42 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 q17 _ (@Tropic.Lin.rscale q5 q17 _ _ (@Tropic.spot_intro q5 q17 10 _ 8849 rfl rfl) q9 _ (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl) 1 2
           (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 11 _ 8849 rfl rfl) _ _ q40 _ _ (@Tropic.spot_intro q5 q17 10 _ 8849 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
         have q43 := Tropic.spot_intro q5 q17 11 (Tropic.Op.sub q5 2 (Scale.v ledgerD)) 8849 rfl rfl
         have q44 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v ledgerD))) (Tropic.Op.leSub q5 2 (Scale.v ledgerD)) (Scale.two_le (QS 510000000))
         have q47 := fun (q41 : ¬Tropic.Promo q5 true q9 (Scale.v ledgerD)) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q40 q41) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 8849 11))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q43 q44) :); (Tropic.Lin.finish q5 q17 true q9 true (Tropic.Pack.spot (Nat.pow 8849 1)) (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8849 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                   (Tropic.Pack.spot (Nat.pow 8849 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 11)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 8849 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 8849 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 11))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 1
                                                                                                   (@Tropic.checked q5 q17 _ 8849 rfl rfl) (Tropic.Step.pos_one q5) :)
         have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
         have q49 := Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl) coarse (Tropic.Step.cmp_link _ q23 _ _ q48 q10) (Tropic.Mag.rootMark q5 (Scale.v G))
         have q51 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q18)
         have q54 := fun (q52 : Tropic.Good q5 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
         have q58 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q13 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
         have q59 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 1))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 6))))) 8849 rfl rfl
         have q61 := fun (q50 : Tropic.Cmp q5 q23 q11 q9) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q11 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl) q50 q54 (Tropic.Mag.rootMark q5 q23) :);
           have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q11 8849 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55) (@Tropic.checked q5 q17 _ 8849 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q5 q17 6 q13 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) q56 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 6 q13 8849 rfl rfl) q58 q10 _ q57 q59 :); (Tropic.Mag.finish _ _ q60 :)
         have q62 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q5 q17 0 q11 8849 rfl rfl) _ _ q40 (Tropic.Step.cost_ub _ _ q61) q54 (Tropic.Mag.twoMark q5 (Scale.v G))
         have q63 := Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q49 _ q62)
         have q64 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q11 8849 rfl rfl) _ q63 (@Tropic.checked q5 q17 _ 8849 rfl rfl)
         have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 6 q13 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) q64
         have q66 := Tropic.spot_intro q5 q17 8 (q14 ^ 100 :) 8849 rfl rfl
         have q68 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 _ _ (@Tropic.spot_intro q5 q17 13 _ 8849 rfl rfl) q6 _ (Tropic.spot_intro q5 q17 9 q6 8849 rfl rfl) q14 _
           (Tropic.spot_intro q5 q17 7 q14 8849 rfl rfl) (@Tropic.Op.subRow q5 q14 q6)))
         have q70 := Tropic.spot_intro q5 q17 13 (Tropic.Op.sub q5 q14 q6) 8849 rfl rfl
         have q71 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 q6) base_cast)
         have q74 := fun (q67 : ¬Tropic.Cmp q5 q23 q6 q14) => have q69 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 7 q14 8849 rfl rfl) q67 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 8849 7))) q69 (Tropic.Pack.spot (Nat.pow 8849 13)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q70 q71) :);
           (Tropic.Lin.finish q5 q17 true q6 true (Tropic.Pack.spot (Nat.pow 8849 9)) (Tropic.spot_intro q5 q17 9 q6 8849 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 13))
              (Tropic.Pack.spot (Nat.pow 8849 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 7))) (Tropic.Pack.spot (Nat.pow 8849 13))))
              (Tropic.Lin.plus _ _ _ _ _ q68 _ q72) 0 (@Tropic.checked q5 q17 _ 8849 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Slack_growth _))) :)
         have q75 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q8
         have q76 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q17 7 q14 8849 rfl rfl) _ _ q66 _ rfl q75
         have q77 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q76) 11
         have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q65 1100) _ q77
         have q81 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q17 15 _ 8849 rfl rfl) (Tropic.Mag.rootMark q5 q6)
         have q82 := Tropic.Mag.ofUnit _ _ q6 _ q18
         have q85 := And.right (And.right (And.right (Slack_growth 0)))
         have q86 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q16 q13)) (Tropic.Op.eqSub q5 q16 q13) q85
         have q87 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q5 q17 16 _ 8849 rfl rfl) (Tropic.Step.of_zero _ _ true q86)
         have q91 := fun (q83 : ¬Tropic.Cmp q5 q23 q16 q13) => have q84 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 6 q13 8849 rfl rfl) q83 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 8849 6))) q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 16))) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q16 _ (@Tropic.Lin.radd q5 q17 _ _
           (@Tropic.spot_intro q5 q17 16 _ 8849 rfl rfl) q13 _ (Tropic.spot_intro q5 q17 6 q13 8849 rfl rfl) q16 _ (Tropic.spot_intro q5 q17 14 q16 8849 rfl rfl) (@Tropic.Op.subRow q5 q16 q13))) _ q88 :);
           (Tropic.Lin.finish q5 q17 true q16 true (Tropic.Pack.spot (Nat.pow 8849 14)) (Tropic.spot_intro q5 q17 14 q16 8849 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 16))
              (Tropic.Pack.spot (Nat.pow 8849 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 6))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 8849 16))))) q89 0 (@Tropic.checked q5 q17 _ 8849 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q16) (@And.left _ _ (Slack_growth 0))) :)
         have q92 := @Nat.le_of_ble_eq_true (Nat.succ 0) 700000000 rfl
         have q93 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q16 q9) (@Iff.refl _) (Slack_gap q92)
         have q94 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 14 q16 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 6 q13 8849 rfl rfl) (Classical.byContradiction q91) (Tropic.Step.cmp_z _ _ _ _ q93) (Tropic.Mag.twoMark q5 q6)
         have q98 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 8849 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 9)))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 9)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 8849 6)))))))) 8849 rfl rfl
         have q100 := fun (q80 : Tropic.Cmp q5 q23 q13 q6) => have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 6 q13 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 q6 8849 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q39)
           (Tropic.Mag.twoMark q5 q6) :); have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q17 q6 q23 q6 _ (Tropic.spot_intro q5 q17 9 q6 8849 rfl rfl) _ _ (@Tropic.spot_intro q5 q17 15 _ 8849 rfl rfl)
           (@Tropic.Step.cost_lb q5 q6) q8 (@Tropic.Mag.twoMark q5 q6)) _ (Tropic.Mag.plus _ _ _ _ q94 _ q95) :); have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q82 _ q81) _ q96 :);
           have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 14 q16 8849 rfl rfl) q93 q10 _ q97 q98 :); (Tropic.Mag.finish _ _ q99 :)
         have q101 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q17 9 q6 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 6 q13 8849 rfl rfl) q100 q8
         have q105 := Tropic.spot_intro q5 q17 17 (Tropic.Op.sub q5 q12 (q14 ^ 100) :) 8849 rfl rfl
         have q106 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q12 _) cols_cast)
         have q117 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 q6) base_cast)
         have q123 := fun (q120 : Tropic.Good q5 true true q14) => have q121 := (Tropic.Step.sign_zero q5 q14 (trop_hnatCast (SlackN 700000000)) q120 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q74) q8 q121 :)
         have q125 := fun (q115 : ¬Tropic.Cmp q5 q23 q14 q6) => have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 9 q6 8849 rfl rfl) q115 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 8849 9))) q116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 13))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q70 q117) :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q14 _
           (@Tropic.Lin.radd q5 q17 _ _ q70 q6 _ (Tropic.spot_intro q5 q17 9 q6 8849 rfl rfl) q14 _ (Tropic.spot_intro q5 q17 7 q14 8849 rfl rfl) (@Tropic.Op.subRow q5 q14 q6))) _ q118 :);
           (Tropic.Lin.finish q5 q17 true q14 true (Tropic.Pack.spot (Nat.pow 8849 7)) (Tropic.spot_intro q5 q17 7 q14 8849 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 13))
              (Tropic.Pack.spot (Nat.pow 8849 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 9))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 8849 13))))) q119 0 (@Tropic.checked q5 q17 _ 8849 rfl rfl) q123 :)
         have q126 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 7 q14 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 9 q6 8849 rfl rfl) (Classical.byContradiction q125) q75 (Tropic.Mag.twoMark q5 (Scale.v G))
         have q129 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 1))) 1099) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 8849 4)) 11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 5)))))
           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 6)))) 1100) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
           (Nat.pow 8849 7)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 8)))) 11))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 6)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 8849 9)))) 1100) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 3))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 8))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 4)))) 11) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 7)))) 1100))))) 8849 rfl rfl
         have q131 := fun (q1 : ¬Scale.Mod G q2) => have q30 := (fun (q28 : Tropic.Good q5 true true q2) => have q29 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast steps) q28 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1 q29 :) :);
           have q32 := (fun (q22 : (¬Tropic.Cmp q5 q23 q2 (q12 ^ 11) :)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q22) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 8849 12))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q24 q25) :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q2 _ (@Tropic.Lin.radd q5 q17 _ _
           (@Tropic.spot_intro q5 q17 12 _ 8849 rfl rfl) _ _ q20 q2 _ (Tropic.spot_intro q5 q17 3 q2 8849 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q26 :); (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 8849 3))
           (Tropic.spot_intro q5 q17 3 q2 8849 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 12)) (Tropic.Pack.spot (Nat.pow 8849 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 3))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 12))))) q27 0 (@Tropic.checked q5 q17 _ 8849 rfl rfl) q30 :) :); have q34 := (fun
           (q21 : Tropic.Good q5 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 _ 10 rfl) q21) :);
           have q35 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q17 4 q12 8849 rfl rfl) _ _ q20 _ rfl q34 :); have q37 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q35 :); have q79 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.plus _ _ _ _ q36 _ q37) _ q78 :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q2 8849 rfl rfl) _ _ q20 (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1)
           (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q103 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q101 1100) _ q102 :); have q111 := (fun (q109 : Tropic.Good q5 true true q12) => Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q32) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q12 _ 10 rfl) (@Tropic.Step.sign_zero q5 q12 (@trop_hnatCast _) q109)) :); have q113 := (fun
           (q104 : (¬Tropic.Cmp q5 q23 q12 (q14 ^ 100) :)) => have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q66 q104) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 8849 17))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q105 q106) :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q12 _ (@Tropic.Lin.radd q5 q17 _ _
           (@Tropic.spot_intro q5 q17 17 _ 8849 rfl rfl) _ _ q66 q12 _ (Tropic.spot_intro q5 q17 4 q12 8849 rfl rfl) (@Tropic.Op.subRow q5 q12 _))) _ q107 :); (Tropic.Lin.finish q5 q17 true q12 true (Tropic.Pack.spot (Nat.pow 8849 4))
           (Tropic.spot_intro q5 q17 4 q12 8849 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 8849 17)) (Tropic.Pack.spot (Nat.pow 8849 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 4))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 8849 17))))) q108 0 (@Tropic.checked q5 q17 _ 8849 rfl rfl) q111 :) :);
           have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 4 q12 8849 rfl rfl) _ _ q66 (Classical.byContradiction q113) q34 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q127 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.times _ _ _ _ q114 11) _ (Tropic.Mag.times _ _ _ _ q126 1100) :); have q128 := (Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q103 _ q127) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q5 q17 1 q9 8849 rfl rfl) _ _ (Tropic.spot_intro q5 q17 3 q2 8849 rfl rfl) q1 q10 _ q128 q129 :); (Tropic.Mag.finish _ _ q130 :)
         exact Classical.byContradiction q131)) (by unfold iterCap; (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                     let q4 := Q 509999999
                                                                     let q5 := Slack 700000000
                                                                     let q6 := Tropic.Step.one q3
                                                                     have q7 := @Iff.mp _ (¬Tropic.Cmp q3 q4 q5 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                     let q9 := Tropic.Step.zero q3
                                                                     have q11 := fun (q8 : Tropic.Good q3 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 q9 q5) (@And.left _ _ (@Slack_growth _))
                                                                       (Tropic.Step.of_zero q3 q5 true q8)
                                                                     have q12 := Tropic.Step.cmp_link q3 (Scale.v root) q5 q6 (@And.right _ _ (@SlackS_cmp _)) q11
                                                                     let q13 := Tropic.Step.cost q3 (Scale.v root)
                                                                     let q14 : (Hy ℝ) := hnatCast base
                                                                     let q15 := Tropic.Step.cost q3 q14
                                                                     let q16 := Slack 680000000
                                                                     let q17 : (Hy ℝ) := hnatCast cols
                                                                     let q18 := q17 ^ 11
                                                                     let q19 := q14 ^ 100
                                                                     have q20 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                           Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 6 (Tropic.Step.cost q3 q5) 4451 rfl rfl
                                                                     let q21 := Tropic.Mag.join q3 q4 q5
                                                                     have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q21)
                                                                     let q23 := Tropic.Step.two q3
                                                                     have q24 := Tropic.Mag.weak _ _ _ q23 _ _ (@Tropic.spot_intro q3 _ 5 q5 4451 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q3 q5) q11 (Tropic.Mag.twoMark q3 q21)
                                                                     have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q20 q22) _ q24
                                                                     have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q6 4451 rfl rfl))) _ q25
                                                                     have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 4451 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 4451 rfl rfl) q7 q12 _ q26
                                                                       (@Tropic.checked q3 _ _ 4451 rfl rfl)
                                                                     have q32 := fun (q30 : Tropic.Good q3 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 q9 q4) (@And.left _ _ (@Q_large _))
                                                                       (Tropic.Step.of_zero q3 q4 true q30)
                                                                     have q33 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                           Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 11 q4 4451 rfl rfl
                                                                     have q34 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                           Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 12 (Tropic.Step.cost q3 q4) 4451 rfl rfl
                                                                     have q35 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 q23 q4)
                                                                     have q36 := Tropic.Mag.weak _ _ _ q23 _ _ q33 _ _ q34 (Tropic.Step.cost_lb q3 q4) q32 (Tropic.Mag.leftMark _ _ _ _ q35)
                                                                     have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ q4 _ (@Tropic.spot_intro q3 _ 12 _ 4451 rfl rfl) (@Tropic.Mag.rightMark q3 _ q23 q4
                                                                       (@Tropic.Mag.rootMark q3 _))) _ q36
                                                                     have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q6 4451 rfl rfl))) _ q37
                                                                     have q39 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                           Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 1 q6 4451 rfl rfl
                                                                     have q40 := @Iff.mp _ (¬Tropic.Cmp q3 q23 q4 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                     have q41 := Tropic.checked q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                        Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 4451 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 12))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 4451 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 11))))))) 4451 rfl rfl
                                                                     have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q33 q40 q12 _ q38 q41
                                                                     have q46 := fun (q44 : Tropic.Good q3 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q44)
                                                                     have q53 := fun (q43 : Tropic.Cmp q3 q23 q13 q6) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q13 4451 rfl rfl) _ _ q39 q43 q46
                                                                       (Tropic.Mag.leftMark _ _ _ _ q35) :); have q48 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.negUnit q3 _ _
                                                                       (@Tropic.Mag.ofOne q3 _ _ q39))) _ q47 :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q13 4451 rfl rfl) _ q48
                                                                       (@Tropic.checked q3 _ _ 4451 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 5 q5 4451 rfl rfl) _ _ q39 (@And.right _ _
                                                                       (@SlackS_cmp _)) q11 q49 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (@Tropic.spot_intro q3 _ 5 q5 4451 rfl rfl) q7 q12 _ q50
                                                                       (@Tropic.checked q3 _ _ 4451 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q51) :)
                                                                     have q54 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                           Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 0 q13 4451 rfl rfl
                                                                     have q55 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                           Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 2 (Scale.v root) 4451 rfl rfl
                                                                     have q56 := Tropic.Mag.weak _ _ _ q23 _ _ q54 _ _ q55 (Tropic.Step.cost_ub _ _ q53) q46 (Tropic.Mag.leftMark _ _ _ _ q35)
                                                                     have q57 := Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q53) q46
                                                                     have q60 := fun (q58 : Tropic.Good q3 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q58)
                                                                     have q70 := fun (q29 : Tropic.Cmp q3 q23 q15 q6) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 q15 4451 rfl rfl) _ _ q39 q29 q60
                                                                       (Tropic.Mag.leftMark _ _ _ _ q35) :); have q62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.negUnit q3 _ _
                                                                       (@Tropic.Mag.ofOne q3 _ _ q39))) _ q61 :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 q15 4451 rfl rfl) _ q62
                                                                       (@Tropic.checked q3 _ _ 4451 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ q39 (@And.left _ _ root_cmp) q57 q63 :); have q65 := (Tropic.Mag.plus _ _ _ _
                                                                       (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.negUnit q3 _ _ (@Tropic.Mag.ofOne q3 _ _ q39))) _ (Tropic.Mag.plus _ _ _ _ q56 _ q64) :);
                                                                       have q66 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q13 4451 rfl rfl) _ q65 (@Tropic.checked q3 _ _ 4451 rfl rfl) :);
                                                                       have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 5 q5 4451 rfl rfl) _ _ q39 (@And.right _ _ (@SlackS_cmp _)) q11 q66 :);
                                                                       have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (@Tropic.spot_intro q3 _ 5 q5 4451 rfl rfl) q7 q12 _ q67 (@Tropic.checked q3 _ _ 4451 rfl rfl) :);
                                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q68) :)
                                                                     have q71 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                     have q72 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q14 _ _ _ 1 1 q71
                                                                     have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                                     let q74 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3)))
                                                                     have q75 := Tropic.X.NF.powDouble _ q74 1 _ _ (@Tropic.X.NF.powFirst q3 _) q73
                                                                     have q76 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q14 _ _ _ 2 1 q71
                                                                     have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                                                                     have q78 := Tropic.X.NF.powStep q3 q74 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14 (nat_lit 2)
                                                                       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14
                                                                       (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) q75 q77
                                                                     have q79 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q14 _ _ _ 3 3 q71
                                                                     have q80 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                                                     have q81 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q14 _ _ _ 6 6 q71
                                                                     have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
                                                                     have q83 := Tropic.X.NF.powDouble _ q74 6 _ _ (Tropic.X.NF.powDouble _ q74 3 _ _ q78 q80) q82
                                                                     have q84 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q14 _ _ _ 12 12 q71
                                                                     have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                                                     have q86 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q14 _ _ _ 24 1 q71
                                                                     have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                                                                     let q88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14 (nat_lit 24) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3)))
                                                                     let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14 (nat_lit 25) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3)))
                                                                     have q90 := Tropic.X.NF.powStep q3 q74 24 q88 q89 (Tropic.X.NF.powDouble _ q74 12 _ _ q83 q85) q87
                                                                     have q91 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q14 _ _ _ 25 25 q71
                                                                     have q92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                                                                     have q93 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q14 _ _ _ 50 50 q71
                                                                     have q94 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
                                                                     have q95 := Tropic.X.NF.powDouble _ q74 50 _ _ (Tropic.X.NF.powDouble _ q74 25 _ _ q90 q92) q94
                                                                     let q96 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3)))
                                                                     have q97 := Tropic.X.NF.powEnd q3 q14 q19 100 q74 q96 rfl (Tropic.X.NF.atom q3 q14) q95
                                                                     have q98 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3)))
                                                                     have q100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) q99
                                                                     have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q98 q100
                                                                     have q102 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q17 q19) (Tropic.X.NF.atom q3 q17) q97 q101
                                                                     have q103 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q17 q19) cols_cast)
                                                                     have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q106 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q107 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14
                                                                       (nat_lit 100) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                                                     have q108 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q106 q107
                                                                     have q113 := fun (q28 : ¬Tropic.Cmp q3 q23 q19 q17) => have q104 := (Tropic.X.D.small q3 true q19 true q17 q99 (Tropic.X.NF.atom q3 q17) q28 :);
                                                                       have q109 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q104 q105) (Tropic.X.D.good _ _ q19 _ _ _ q102 q103) q108 :);
                                                                       have q110 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q3 q14 q19 50 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q109 q97 q98) :); have q111 := (@Iff.mp
                                                                       (Tropic.Good q3 false false q19) (Tropic.Good q3 false false q14) (Tropic.Step.pow_zero_link q3 q14 q19 99 rfl) q110 :);
                                                                       (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q70) q60 q111 :)
                                                                     have q116 := fun (q114 : Tropic.Good q3 false false q19) => Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q70) q60 (@Iff.mp _ _
                                                                       (Tropic.Step.pow_zero_link q3 q14 q19 99 rfl) q114)
                                                                     have q117 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q116
                                                                     have q118 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                            Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 8 q17 4451 rfl rfl
                                                                     have q119 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                            Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 9 q18 4451 rfl rfl
                                                                     have q120 := Tropic.Mag.ofPow _ _ _ _ q118 _ _ q119 _ (@Eq.refl (Hy ℝ) q18) q117
                                                                     have q121 := Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.cost_ub _ _ q70) q60
                                                                     have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ q21 q5 _ _ q55 q6 _ q39 (@And.left _ _ (@SlackS_cmp _)) q57 q22) _
                                                                       (@Tropic.Mag.weak q3 _ q21 q23 q13 _ q54 _ _ q55 (Tropic.Step.cost_ub _ _ q53) q46 (Tropic.Mag.twoMark q3 q21))
                                                                     have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q21 _ (@Tropic.Mag.negUnit q3 _ _ (@Tropic.Mag.ofOne q3 _ _ q39))) _ q122
                                                                     have q124 := Tropic.Mag.forceMark _ _ _ _ _ q54 _ q123 (@Tropic.checked q3 _ _ 4451 rfl rfl)
                                                                     have q125 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 4 q14 4451 rfl rfl) _ _ q39 (@And.right _ _ root_cmp) q121 q124
                                                                     have q126 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 _ q21 q23 q15 _ (@Tropic.spot_intro q3 _ 3 q15 4451 rfl rfl) q14 _ (@Tropic.spot_intro q3 _ 4 q14 4451 rfl rfl)
                                                                       (Tropic.Step.cost_ub _ _ q70) q60 (Tropic.Mag.twoMark q3 q21)) _ q125
                                                                     have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q21 _ (@Tropic.Mag.negUnit q3 _ _ (@Tropic.Mag.ofOne q3 _ _ q39))) _ q126
                                                                     have q128 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 q15 4451 rfl rfl) _ q127 (@Tropic.checked q3 _ _ 4451 rfl rfl)
                                                                     have q129 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                            Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 3 q15 4451 rfl rfl
                                                                     have q130 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q129 q128) 1100
                                                                     have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q120) _ q130
                                                                     have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ q21 _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 1 q6 4451 rfl rfl))) _ q131
                                                                     have q133 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                            Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 4 q14 4451 rfl rfl
                                                                     have q134 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                            Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 10 q19 4451 rfl rfl
                                                                     have q135 := Tropic.Mag.ofPow _ _ _ _ q133 _ _ q134 _ (@Eq.refl (Hy ℝ) q19) q121
                                                                     have q136 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q135) 11
                                                                     have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q3 _ q21 _ (@Tropic.Mag.weak q3 _ q21 q23 q14 _ (@Tropic.spot_intro q3 _ 4 q14 4451 rfl rfl) q15 _ q129
                                                                       (@Tropic.Step.cost_lb q3 q14) q121 (Tropic.Mag.twoMark q3 q21)) 1100) _ q136
                                                                     have q142 := Tropic.Op.subRow q3 (hnatCast steps) (hnatCast (SlackN 680000000))
                                                                     have q143 := Tropic.X.NF.atom q3 (hnatCast (SlackN 680000000))
                                                                     have q144 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (SlackN 680000000)) (nat_lit 1) (@Cash.Proof.eps
                                                                       (Hy ℝ) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q145 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3)
                                                                       (hnatCast steps) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                                                     have q146 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q144 q145
                                                                     have q147 := Tropic.X.NF.sub _ _ _ _ _ _ _ q142 (Tropic.X.NF.atom q3 (hnatCast steps)) q143 q146
                                                                     have q149 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q17 _ _ _ 2 2 q71
                                                                     have q150 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
                                                                     have q151 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q17 _ _ _ 1 1 q71
                                                                     have q152 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
                                                                     have q153 := Tropic.X.NF.powDouble _ q99 1 _ _ (Tropic.X.NF.powFirst q3 q99) q152
                                                                     have q154 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q17 _ _ _ 4 1 q71
                                                                     have q155 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 rfl
                                                                     have q156 := Tropic.X.NF.powStep q3 q99 4 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17 (nat_lit 4)
                                                                       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17
                                                                       (nat_lit 5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.powDouble _ q99 2 _ _ q153 q150) q155
                                                                     have q157 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q17 _ _ _ 5 5 q71
                                                                     have q158 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q157 rfl
                                                                     have q159 := @Cash.Proof.preB _ (Tropic.X.NF.setup q3) q17 _ _ _ 10 1 q71
                                                                     have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
                                                                     let q161 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17 (nat_lit 10) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3)))
                                                                     let q162 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17 (nat_lit 11) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3)))
                                                                     have q163 := Tropic.X.NF.powStep q3 q99 10 q161 q162 (Tropic.X.NF.powDouble _ q99 5 _ _ q156 q158) q160
                                                                     have q164 := Tropic.X.NF.powEnd q3 q17 q18 11 q99 q162 rfl (Tropic.X.NF.atom q3 q17) q163
                                                                     have q166 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17 (nat_lit 11) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q167 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3)
                                                                       (hnatCast steps) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3) q17 (nat_lit 11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                                                     have q168 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3)
                                                                       (hnatCast (SlackN 680000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17 (nat_lit 11) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf
                                                                       (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast steps) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))))
                                                                     have q169 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q167 q168
                                                                     have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17 (nat_lit 11) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q171 q145
                                                                     have q173 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 (hnatCast steps) q18) (Tropic.X.NF.atom q3 (hnatCast steps)) q164 q172
                                                                     have q174 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q18) steps_cast)
                                                                     have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast steps) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q176 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q3))
                                                                     have q177 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q171 q175 q176
                                                                     have q178 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q173 q174) q177
                                                                     have q179 := Tropic.Op.subRow q3 (hnatCast (SlackN 680000000)) q16
                                                                     have q180 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q181 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3)
                                                                       (hnatCast (SlackN 680000000)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                                                     have q182 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q180 q181
                                                                     have q183 := Tropic.X.NF.sub _ _ _ _ _ _ _ q179 q143 (Tropic.X.NF.atom q3 q16) q182
                                                                     have q184 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q16) (@SlackN_cast _))
                                                                     have q185 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q3) q162 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩)
                                                                       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast steps) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))) (@Cash.Proof.node (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) (hnatCast (SlackN 680000000))
                                                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3)))))
                                                                     have q186 := Tropic.X.D.plus _ _ _ _ _ _ q178 (Tropic.X.D.good _ _ q16 _ _ _ q183 q184) q185
                                                                     have q187 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q16
                                                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                                                     have q188 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q144 q187
                                                                     have q189 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q16
                                                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                                                     have q190 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q188 q177 q189
                                                                     have q194 := @Nat.le_of_ble_eq_true (Nat.succ 680000000) 700000000 rfl
                                                                     have q195 := @Iff.mp _ (¬Tropic.Cmp q3 q5 q16 q6) (@Iff.refl _) (Slack_gap q194)
                                                                     have q198 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q17 q19) cols_cast)
                                                                     have q199 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q98 q105 q176
                                                                     have q200 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q17 _ _ _ q102 q198) q199
                                                                     have q202 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q14 (nat_lit 100) (@Cash.Proof.eps (Hy ℝ)
                                                                       (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q203 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q3) q17
                                                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q3))))
                                                                     have q204 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q98 q203
                                                                     have q208 := Iff.mpr (Tropic.Step.pow_odd q3 q17 q18 5 rfl false) (Cash.NSARules.nat_nonneg cols)
                                                                     have q211 := fun (q197 : ¬Tropic.Cmp q3 q23 q17 q19) => have q201 := (Tropic.X.D.small q3 true q17 true q19 q96 q97 q197 :); have q205 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                       (Tropic.X.D.negate _ _ _ _ _ q201 q202) q200 q204 :); have q206 := (Tropic.X.D.doneNeg _ _ _ _ _ q205 (Tropic.X.NF.atom q3 q17) q106 :); have q207 := (Iff.mpr
                                                                       (Tropic.Step.pow_odd q3 q17 q18 5 rfl true) q206 :); have q209 := (@Iff.mp (Tropic.Good q3 false false q18) (Tropic.Good q3 false false q17)
                                                                       (Tropic.Step.pow_zero_link q3 q17 q18 10 rfl) (Tropic.Step.sign_zero _ _ q208 q207) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) q116 q209 :)
                                                                     have q212 := Tropic.Mag.weak _ _ _ _ _ _ q118 _ _ q134 (Classical.byContradiction q211) q117 (Tropic.Mag.twoMark q3 q21)
                                                                     have q215 := Tropic.spot_intro q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                            Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) 7 q16 4451 rfl rfl
                                                                     have q216 := Tropic.checked q3 ({ base := 4451, env := Tropic.fork q3 5 (Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q13) (Tropic.fork q3 1 (fun h => q6) fun h =>
                                                                                                         Scale.v root)) (Tropic.fork q3 3 (fun h => q15) (Tropic.fork q3 4 (fun h => q14) fun h => q5))) (Tropic.fork q3 8 (Tropic.fork q3 6
                                                                       (fun h => Tropic.Step.cost q3 q5) (Tropic.fork q3 7 (fun h => q16) fun h => q17)) (Tropic.fork q3 10 (Tropic.fork q3 9 (fun h => q18) fun h => q19) (Tropic.fork q3 11
                                                                       (fun h => q4) fun h => Tropic.Step.cost q3 q4))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 4451 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 1)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                       (Nat.pow 4451 8)) 11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 9)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 3))) 1100)))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 4451 4)))) 1100) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4451 4)) 100) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 4451 10)))) 11)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 7))))
                                                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4451 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4451 8)))) 11))))) 4451 rfl rfl
                                                                     have q219 := fun (q1 : ¬steps ≤ SlackN 680000000) => have q141 := (fun (q139 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (hnatCast steps) (hnatCast
                                                                       (SlackN 680000000)))) => q1 (@Iff.mpr _ _ (@Tropic.X.Map.weak q3 _ _ _ _) (@Tropic.Step.sign_cover q3 _ q139)) :); have q148 := (Tropic.X.D.good _ _ q16 _ _ _ q147
                                                                       (Classical.byContradiction q141) :); have q193 := (fun (q138 : ¬Tropic.Cmp q3 q23 q16 q18) => have q165 := (Tropic.X.D.small q3 true q16 true q18 q162 q164 q138 :);
                                                                       have q170 := (Tropic.X.D.plus _ _ _ _ _ _ q148 (Tropic.X.D.negate _ _ _ _ _ q165 q166) q169 :); have q191 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                                       (Tropic.X.D.plus _ _ _ _ _ _ q170 q186 q190) (Tropic.X.NF.atom q3 q16) q180 :); (@Iff.mp (0 < q16) (¬Tropic.Good q3 true true q16) (Tropic.Op.ltNot q3 q9 q16)
                                                                       (@And.left _ _ (@Slack_growth _)) q191 :) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 7 q16 4451 rfl rfl) _ _ q119
                                                                       (Classical.byContradiction q193) (Tropic.Step.cmp_z _ _ _ _ q195) (Tropic.Mag.twoMark q3 q21) :); have q213 := (Tropic.Mag.plus _ _ _ _ q196 _
                                                                       (Tropic.Mag.times _ _ _ _ q212 11) :); have q214 := (Tropic.Mag.plus _ _ _ _ q132 _ (Tropic.Mag.plus _ _ _ _ q137 _ q213) :);
                                                                       have q217 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q215 q195 q12 _ q214 q216 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q217) :)
                                                                     exact Classical.byContradiction q219)) g
  let r := variance X / G.res cols
  have cp : 0 < G.res cols := by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : (Hy ℝ) := hnatCast cols
                                  let q3 := Scale.res G q2
                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                  let q7 := Tropic.Step.one q6
                                  let q9 := Slack 700000000
                                  have q11 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Slack_growth _))
                                    (Tropic.Step.of_zero q6 q9 true q8)
                                  have q12 := Tropic.Step.cmp_link q6 (Scale.v root) q9 q7 (@And.right _ _ (@SlackS_cmp _)) q11
                                  let q13 := q2 - Scale.R.val q3
                                  let q14 := Tropic.Step.cost q6 (hnatCast base)
                                  let q15 : (Hy ℝ) := hnatCast base ^ 100
                                  let q16 := Tropic.Step.cost q6 (Scale.v root)
                                  have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q18 : (Tropic.Basis q6) := { base := 409, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q7) fun h => q14)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                                     (fun h => hnatCast base) fun h => q15) (Tropic.fork q6 5 (fun h => q2) fun h => Tropic.Op.sub q6 q2 q15))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h =>
                                    Tropic.Op.sub q6 (hnatCast base) q9) fun h => q9) (Tropic.fork q6 9 (fun h => q16) fun h => Scale.v root)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v root))
                                    (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q9) fun h => Scale.R.val q3))) }
                                  have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl)
                                  have q20 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q19)
                                  have q21 := Tropic.spot_intro q6 q18 3 (hnatCast base) 409 rfl rfl
                                  let q23 := Tropic.Step.two q6
                                  have q25 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q9 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                  have q26 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q19)
                                  have q31 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ q19
                                  have q33 := fun (q24 : Tropic.Cmp q6 q23 (Tropic.Step.cost q6 q9) q7) => have q27 := (Tropic.Mag.plus _ _ _ _ q26 _ (@Tropic.Mag.weak q6 q18 _ q23 _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q7 _
                                    (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) q24 (@Tropic.Step.cmp_link q6 q23 q9 _ (@Tropic.Step.cost_lb q6 q9) q11) (@Tropic.Mag.twoMark q6 _)) :); have q28 := (Tropic.Mag.forceMark _ _ _ _ _
                                    (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) _ q27 (@Tropic.checked q6 q18 _ 409 rfl rfl) :); have q29 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q28 :);
                                    have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q6 q18 _ q23 q9 _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) (@Tropic.Step.cost_lb q6 q9) q11
                                    (@Tropic.Mag.twoMark q6 _)) :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) q25 q12 _
                                    (Tropic.Mag.plus _ _ _ _ q31 _ q30) (@Tropic.checked q6 q18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :)
                                  have q34 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q19)
                                  have q37 := fun (q35 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q35)
                                  have q43 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 7 _ 409 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) _ _ q21
                                    (@Tropic.Op.subRow q6 _ q9)))
                                  have q44 := Tropic.spot_intro q6 q18 7 (Tropic.Op.sub q6 (hnatCast base) q9) 409 rfl rfl
                                  have q45 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) base_cast)
                                  have q48 := fun (q42 : ¬Tropic.Cmp q6 q23 q9 (hnatCast base)) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q42)
                                    (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q44 q45) :);
                                    (Tropic.Lin.finish q6 q18 true q9 true (Tropic.Pack.spot (Nat.pow 409 8)) (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 409 7)) (Tropic.Pack.spot (Nat.pow 409 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 3)))
                                       (Tropic.Pack.spot (Nat.pow 409 7)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 0 (@Tropic.checked q6 q18 _ 409 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _
                                    (@Slack_growth _))) :)
                                  have q49 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q11
                                  have q50 := Tropic.Mag.weak _ _ _ q23 _ _ q21 _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) (Tropic.Step.cost_lb q6 (hnatCast base)) q49 (Tropic.Mag.rootMark q6 q23)
                                  have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) _ _ q21 (Classical.byContradiction q48) q11 (Tropic.Mag.rootMark q6 q23)
                                  have q57 := fun (q22 : Tropic.Cmp q6 q23 q14 q7) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) q22 q37
                                    (Tropic.Mag.rootMark q6 q23) :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q38) (@Tropic.checked q6 q18 _ 409 rfl rfl) :);
                                    have q40 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) q39 :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q18 q23 q23 _ _
                                    (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q33) (@Tropic.Step.cmp_link q6 q23 q9 _ (@Tropic.Step.cost_lb q6 q9) q11)
                                    (@Tropic.Mag.rootMark q6 q23)) _ q40 :); have q52 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) :); have q53 := (Tropic.Mag.forceMark _ _ _ _ _
                                    (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) _ q52 (@Tropic.checked q6 q18 _ 409 rfl rfl) :); have q54 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q53 :);
                                    have q55 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q19) _ q54 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q33 q12 _ q55 (@Tropic.checked q6 q18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :)
                                  have q58 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) _ _ q21 (Tropic.Step.cost_ub _ _ q57) q37 (Tropic.Mag.twoMark q6 (Scale.v G))
                                  have q59 := Tropic.spot_intro q6 q18 10 (Scale.v root) 409 rfl rfl
                                  have q61 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q18 _ (@Tropic.Lin.rscale q6 q18 _ _ (@Tropic.spot_intro q6 q18 11 _ 409 rfl rfl) q7 _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) 1 2
                                    (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 12 _ 409 rfl rfl) _ _ q59 _ _ (@Tropic.spot_intro q6 q18 11 _ 409 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                  have q62 := Tropic.spot_intro q6 q18 12 (Tropic.Op.sub q6 2 (Scale.v root)) 409 rfl rfl
                                  have q63 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v root))) (Tropic.Op.leSub q6 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                  have q66 := fun (q60 : ¬Tropic.Promo q6 true q7 (Scale.v root)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q59 q60)
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 12))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q62 q63) :);
                                    (Tropic.Lin.finish q6 q18 true q7 true (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 409 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 12))
                                       (Tropic.Pack.spot (Nat.pow 409 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 10))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 409 12))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 1 (@Tropic.checked q6 q18 _ 409 rfl rfl) (Tropic.Step.pos_one q6) :)
                                  have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
                                  have q68 := Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) u (Tropic.Step.cmp_link _ q23 _ _ q67 q12) (Tropic.Mag.rootMark q6 (Scale.v G))
                                  have q72 := fun (q70 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q70)
                                  have q81 := fun (q69 : Tropic.Cmp q6 q23 q16 q7) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q16 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) q69 q72
                                    (Tropic.Mag.rootMark q6 q23) :); have q74 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q16 409 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q73) (@Tropic.checked q6 q18 _ 409 rfl rfl) :);
                                    have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q11 q74 :);
                                    have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q18 q23 q23 _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q9 _ (Tropic.spot_intro q6 q18 8 q9 409 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q33)
                                    (@Tropic.Step.cmp_link q6 q23 q9 _ (@Tropic.Step.cost_lb q6 q9) q11) (Tropic.Mag.rootMark q6 q23)) _ q75 :); have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) _
                                    (Tropic.Mag.plus _ _ _ _ q34 _ q76) (@Tropic.checked q6 q18 _ 409 rfl rfl) :); have q78 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q77 :);
                                    have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q19) _ q78 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) _ _
                                    (@Tropic.spot_intro q6 q18 13 _ 409 rfl rfl) q33 q12 _ q79 (@Tropic.checked q6 q18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :)
                                  have q82 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q6 q18 9 q16 409 rfl rfl) _ _ q59 (Tropic.Step.cost_ub _ _ q81) q72 (Tropic.Mag.twoMark q6 (Scale.v G))
                                  have q83 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q68 _ q82)
                                  have q84 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q18 9 q16 409 rfl rfl) _ q83 (@Tropic.checked q6 q18 _ 409 rfl rfl)
                                  have q85 := Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) (@And.right _ _ root_cmp) q49 q84
                                  have q86 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q58 _ q85)
                                  have q87 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 409 rfl rfl) _ q86 (@Tropic.checked q6 q18 _ 409 rfl rfl)
                                  have q88 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) q87
                                  have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 409 rfl rfl))) _ (Tropic.Mag.times _ _ _ _ q88 100)
                                  have q92 := Tropic.spot_intro q6 q18 6 (Tropic.Op.sub q6 q2 q15) 409 rfl rfl
                                  have q93 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q15) cols_cast)
                                  have q98 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ q92 q15 _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl)
                                    (@Tropic.Op.subRow q6 q2 q15)))
                                  have q100 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q15) cols_cast)
                                  have q104 := fun (q102 : Tropic.Good q6 true true q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q15 99 rfl)
                                    (@Tropic.Step.sign_zero q6 q15 (@Tropic.Step.pow_even q6 _ q15 50 rfl) q102))
                                  have q106 := fun (q97 : ¬Tropic.Cmp q6 q23 q15 q2) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) q97 :); have q101 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) q99 (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q92 q100) :);
                                    (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))
                                       (Tropic.Pack.spot (Nat.pow 409 6)))) (Tropic.Lin.plus _ _ _ _ _ q98 _ q101) 0 (@Tropic.checked q6 q18 _ 409 rfl rfl) q104 :)
                                  have q109 := fun (q107 : Tropic.Good q6 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q15 99 rfl) q107)
                                  have q112 := fun (q96 : Tropic.Good q6 true true q2) => have q110 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast cols) q96 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q109 q110 :)
                                  have q114 := fun (q90 : ¬Tropic.Cmp q6 q23 q2 q15) => have q91 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) q90 :); have q94 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 6))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q92 q93) :); have q95 := (Tropic.Lin.plus _ _ _ _ _
                                    (@Tropic.Lin.ofZero q6 q18 _ q2 _ (@Tropic.Lin.radd q6 q18 _ _ (@Tropic.spot_intro q6 q18 6 _ 409 rfl rfl) q15 _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) q2 _
                                    (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) (@Tropic.Op.subRow q6 q2 q15))) _ q94 :);
                                    (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 409 6))))) q95 0 (@Tropic.checked q6 q18 _ 409 rfl rfl) q112 :)
                                  have q115 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q109
                                  have q116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) (Classical.byContradiction q114) q115 (Tropic.Mag.twoMark q6
                                    (Scale.v G))
                                  have q117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 _ _ (@Tropic.Mag.ofPow q6 q18 _ _ q21 q15 _ (@Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) 100 rfl q49)) _ q116
                                  have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q18 _ _ (@Tropic.Mag.weak q6 q18 _ q23 _ _ q21 q14 _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl) (Tropic.Step.cost_lb q6 (hnatCast base)) q49
                                    (Tropic.Mag.twoMark q6 (Scale.v G))) 100) _ q117
                                  have q120 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 409 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 q2 409 rfl rfl) q4 q12 _
                                    (Tropic.Mag.plus _ _ _ _ q89 _ q118) (@Tropic.checked q6 q18 _ 409 rfl rfl) :); (Tropic.Mag.finish _ _ q119 :)
                                  have q121 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q120)
                                  have q122 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q13) (@Iff.refl _) q121
                                  have q124 := Tropic.spot_intro q6 q18 14 (Scale.R.val q3) 409 rfl rfl
                                  have q125 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) _ _ q124 _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) (Tropic.Op.subRow q6 q2 (Scale.R.val q3))
                                  have q126 := Tropic.Lin.rzPlus _ _ _ q125 _ (@Tropic.Lin.rzNeg q6 q18 _ (@Tropic.Lin.radd q6 q18 _ _ q92 q15 _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) q2 _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl)
                                    (@Tropic.Op.subRow q6 q2 q15)))
                                  have q137 := Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.plus q6 q18 _ _ (@Tropic.Mag.times q6 q18 _ _ (@Tropic.Mag.scaleLB q6 q18 _ _ _ (Tropic.spot_intro q6 q18 2 q14 409 rfl rfl)) 100) _
                                    (@Tropic.Mag.times q6 q18 _ _ q58 100))
                                  have q138 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) (Classical.byContradiction q106) q109 (Tropic.Mag.twoMark q6
                                    (Scale.v G))
                                  have q144 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))))) (Tropic.Pack.swap (Tropic.Pack.times
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5))) 1))) 409 rfl rfl
                                  have q149 := Tropic.checked q6 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 2)) 100) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 3))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 2)))) 100))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 409 3)) 100) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 409 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 409 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))))))) 409 rfl rfl
                                  have q151 := fun (q1 : ¬0 < q3) => have q129 := (fun (q127 : ¬Tropic.Good q6 true true (Scale.R.val q3)) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ q3) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ _) q127)) :);
                                    have q130 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q124 (Classical.byContradiction q129) :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q126) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 409 14))) q130 :); have q135 := (fun (q123 : ¬Tropic.Promo q6 true q15 q13) => have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) q123 :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))) q132 (Tropic.Pack.spot (Nat.pow 409 6))
                                    (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q92 q100) :); (Tropic.Lin.finish q6 q18 true q15 true (Tropic.Pack.spot (Nat.pow 409 4)) (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 6)) (Tropic.Pack.spot (Nat.pow 409 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 409 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))) (Tropic.Pack.spot (Nat.pow 409 6)))) (Tropic.Lin.plus _ _ _ _ _ q131 _ q133) 0
                                    (@Tropic.checked q6 q18 _ 409 rfl rfl) q104 :) :); have q136 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q135) :); have q140 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q124
                                    (Classical.byContradiction q129) :); have q146 := (fun (q139 : ¬Tropic.Cmp q6 q23 q2 q13) => have q141 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) q139 :);
                                    have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 14))) q140 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))) q141 :); have q143 := (Tropic.Lin.plus _ _ _ _ _
                                    (@Tropic.Lin.ofZero q6 q18 _ q2 _ q125) _ q142 :); (Tropic.Lin.finish q6 q18 true q2 true (Tropic.Pack.spot (Nat.pow 409 5)) (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 409 0)) (Tropic.Pack.spot (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 409 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 409 0))))) q143 0 q144 q112 :) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q18 5 q2 409 rfl rfl) _ _
                                    (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) (Classical.byContradiction q146) q115 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q148 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q18 _ _
                                    (@Tropic.Mag.negUnit q6 q18 _ (@Tropic.Mag.ofPow q6 q18 _ _ q21 q15 _ (Tropic.spot_intro q6 q18 4 q15 409 rfl rfl) 100 rfl q49))) _ (Tropic.Mag.plus _ _ _ _ q138 _ q147) :);
                                    have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q18 0 q13 409 rfl rfl) _ _ (Tropic.spot_intro q6 q18 1 q7 409 rfl rfl) q122 (Tropic.Step.cmp_link _ q23 _ _ q136 q109) _
                                    (Tropic.Mag.plus _ _ _ _ q137 _ q148) q149 :); (Tropic.Mag.finish _ _ q150 :)
                                  exact Classical.byContradiction q151)
  have v : variance X = G.res cols * r := by unfold r; field_simp
  have rp : 0 < r := div_pos (by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                  have q3 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                  have q4 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q3)
                                  have q5 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q2 q4)
                                  have q6 := @tape_nonempty Col Row
                                  have q7 := @Scale.instIsStrictOrderedRingR G
                                  let q8 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q7 }
                                  let q9 := variance X - 0
                                  let q10 := Tropic.Step.zero q8
                                  let q11 := max q9 0
                                  let q12 := Tropic.Op.sub q8 q11 q10
                                  let q13 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q10) fun h => variance X)) (Tropic.fork q8 3 (fun h =>
                                    Tropic.Op.sub q8 q11 q9) (Tropic.fork q8 4 (fun h => q11) fun h => q12)) }
                                  have q14 := Tropic.spot_intro q8 q13 3 (Tropic.Op.sub q8 q11 q9) 15 rfl rfl
                                  have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q8 q13 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 4 q11 15 rfl rfl) (Tropic.Op.subRow q8 q11 q9)
                                  have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q13 5 q12 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q10 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 4 q11 15 rfl rfl) (Tropic.Op.subRow q8 q11 q10)
                                  have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                  have q18 := Tropic.spot_intro q8 q13 2 (variance X) 15 rfl rfl
                                  have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q13 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q10 15 rfl rfl) _ _ q18 (Tropic.Op.subRow q8 (variance X) q10)
                                  have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q17
                                  have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q10)
                                  have q22 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q8 q13 1 q10 15 rfl rfl) q21
                                  have q23 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q22 2
                                  have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q20) _ q23
                                  let q32 := Tropic.Step.one q8
                                  have q34 := fun (q31 : ¬Tropic.Cmp q8 (Scale.res G (hnatCast (Clock.q c))) q32 q11) => @Iff.mp _ (¬¬Grow (Clock.d c) 1 q11) (@Iff.refl _) var (@Iff.mpr _ _ (@Iff.refl _) q31)
                                  have q37 := fun (q35 : Tropic.Good q8 false false q32) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q35)
                                  have q38 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q37
                                  have q39 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q8 q13 1 q10 15 rfl rfl) rfl
                                  have q43 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                    (Nat.pow 15 4)) 1))) 15 rfl rfl
                                  have q45 := fun (q30 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q11 q12) => have q40 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q13 5 q12 15 rfl rfl) q30 :);
                                    have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q39 (Tropic.Pack.spot (Nat.pow 15 5)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q13 _ q11 _
                                    (Tropic.Lin.rzNeg _ _ _ q16)) _ q41 :); (Tropic.Lin.finish q8 q13 false q11 false (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q8 q13 4 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.spot (Nat.pow 15 5)))) q42 0 q43 q38 :)
                                  have q47 := fun (q29 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q11 q9)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q38 (Tropic.Op.maxComp q8 q9 q10 q29)
                                  have q48 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q47)
                                  have q53 := fun (q50 : Tropic.Good q8 true true q12) => have q51 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q8 q9 q10) q50 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q38 q51 :)
                                  have q55 := fun (q1 : ¬0 < variance X) => have q27 := (fun (q25 : ¬Tropic.Good q8 true true (variance X)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 q10 _) q25) :);
                                    have q28 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q18 (Classical.byContradiction q27) :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q28 (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q14 q48) :);
                                    (Tropic.Lin.finish q8 q13 true q12 true (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q49) 0 (@Tropic.checked q8 q13 _ 15 rfl rfl) q53 :)
                                  exact Classical.byContradiction q55)) cp
  have pay : ¬ ledgerD.Tiny r.val := by
    unfold ledgerD at *
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 : (Hy ℝ) := hnatCast (Clock.q c)
     let q6 := Tropic.Step.one q4
     let q8 := Scale.R.val (Scale.res G q5)
     let q9 := q5 - q8
     let q14 := Scale.v (QS 510000000)
     have q19 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
     have q20 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
     have q21 := @instAirArrOfSmallRoot _ _ instSmallRootCol (@instAirOfSmallRoot _ q20)
     have q22 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q19 q21)
     have q23 := @tape_nonempty Col Row
     let q24 := variance X - 0
     let q25 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q24) (@Scale.R.val G 0)
     let q26 := Tropic.Step.zero q4
     let q27 := Tropic.Op.sub q4 q25 q26
     let q28 : (Hy ℝ) := hnatCast cols
     let q29 := Scale.R.val (Scale.res G q28)
     have q30 := Tropic.Op.subRow q4 (Scale.R.val (variance X)) q26
     let q31 := Tropic.Step.cost q4 q14
     let q32 := Q 510000000
     have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q34 := Tropic.Step.cost q4 q5
     let q35 := Tropic.Step.cost q4 q8
     let q36 : (Hy ℝ) := hnatCast base
     let q37 := q36 ^ 100
     let q38 := Slack 700000000
     let q39 := Slack 0
     let q40 := q28 - q29
     let q41 := @Tropic.Basis.mk q4 (nat_lit 817) (@Tropic.fork q4 (nat_lit 14) (Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q31) (Tropic.fork q4 1 (fun h => q6) fun h => q14)) (Tropic.fork q4 4 (Tropic.fork q4 3
       (fun h => q5) fun h => q32) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 q14))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => q9) fun h => q34) (Tropic.fork q4 9 (fun h => q8) fun h => q35))
       (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => Scale.R.val r) fun h => q25) (Tropic.fork q4 13 (fun h => q29) fun h => q29 * Scale.R.val r)))) (@Tropic.fork q4 (nat_lit 22) (@Tropic.fork q4 (nat_lit 18) (@Tropic.fork q4 (nat_lit 16)
       (@Tropic.fork q4 (nat_lit 15) (fun h => q27) (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (variance X)) (@Scale.R.val G 0))) (Tropic.fork q4 17 (fun h => q26) fun h =>
       Scale.R.val (variance X))) (@Tropic.fork q4 (nat_lit 20) (@Tropic.fork q4 (nat_lit 19) (fun (h : ℕ) => @Tropic.Op.sub q4 q25 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val
       (variance X)) (@Scale.R.val G 0))) (fun h => Tropic.Op.sub q4 (Scale.R.val (variance X)) (q29 * Scale.R.val r))) (Tropic.fork q4 21 (fun h => q36) fun h => q37))) (Tropic.fork q4 26 (Tropic.fork q4 24 (Tropic.fork q4 23 (fun h =>
       q38) fun h => q28) (Tropic.fork q4 25 (fun h => Tropic.Op.sub q4 q36 q38) fun h => Tropic.Op.sub q4 q39 q32)) (Tropic.fork q4 28 (Tropic.fork q4 27 (fun h => q39) fun h => Tropic.Step.cost q4 q38) (Tropic.fork q4 29 (fun h =>
       Tropic.Op.sub q4 q28 q37) fun h => q40)))))
     have q42 := Tropic.spot_intro q4 q41 16 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (variance X)) (@Scale.R.val G 0)) 817 rfl rfl
     have q43 := Tropic.spot_intro q4 q41 18 (Scale.R.val (variance X)) 817 rfl rfl
     have q44 := Tropic.Lin.radd _ _ _ _ q42 _ _ (Tropic.spot_intro q4 q41 17 q26 817 rfl rfl) _ _ q43 q30
     have q45 := Tropic.Op.subRow q4 q25 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (variance X)) (@Scale.R.val G 0))
     have q46 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q41 19 _ 817 rfl rfl) _ _ q42 _ _ (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) q45
     have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q44) _ q46
     have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q41 _ (@Tropic.Lin.radd q4 q41 q27 _ (@Tropic.spot_intro q4 q41 15 q27 817 rfl rfl) q26 _ (Tropic.spot_intro q4 q41 17 q26 817 rfl rfl) q25 _
       (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) (@Tropic.Op.subRow q4 q25 q26))) _ (@Tropic.Lin.radd q4 q41 _ _ (@Tropic.spot_intro q4 q41 20 _ 817 rfl rfl) _ _ (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) _ _ q43
       (@Tropic.Op.subRow q4 _ _))
     have q49 := Tropic.Lin.ofZero _ _ true q27 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q48)
     have q50 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q26)
     have q51 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q4 q41 17 q26 817 rfl rfl) q50
     have q52 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 817 17)) q51 2
     let q55 := Tropic.Step.two q4
     have q56 := Tropic.Lin.ofZero _ _ false q25 _ (@Tropic.Lin.rzNeg q4 q41 _ (@Tropic.Lin.radd q4 q41 q27 _ (@Tropic.spot_intro q4 q41 15 q27 817 rfl rfl) q26 _ (Tropic.spot_intro q4 q41 17 q26 817 rfl rfl) q25 _
       (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) (@Tropic.Op.subRow q4 q25 q26)))
     have q57 := Tropic.Lin.ofGood _ _ false q25 false _ _ (Tropic.spot_intro q4 q41 17 q26 817 rfl rfl) rfl
     have q62 := fun (q60 : ¬Grow (Clock.d c) 1 (max q24 0)) => @Iff.mp _ (¬¬Grow (Clock.d c) 1 (max q24 0)) (@Iff.refl _) var (@Iff.mpr _ _ (@Iff.refl _) q60)
     have q63 := @Iff.mp _ (Tropic.Cmp q4 q8 q6 q25) (@RTrop.grow G _ _ _) (Classical.byContradiction q62)
     have q64 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
     have q65 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) q32 q6) (@Iff.refl _) (Q_gap q64)
     have q66 := Tropic.Step.cmp_link q4 q14 q32 q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q65)
     have q68 := fun (q54 : ¬Tropic.Cmp q4 q55 q25 q27) => have q58 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q41 15 q27 817 rfl rfl) q54 :); have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 817 17)) q57 (Tropic.Pack.spot (Nat.pow 817 15)) q58 :); (Tropic.Lin.finish q4 q41 false q25 false (Tropic.Pack.spot (Nat.pow 817 12)) (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 15)) (Tropic.Pack.spot (Nat.pow 817 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 817 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 17)) (Tropic.Pack.spot (Nat.pow 817 15)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q59) 0
                                                                            (@Tropic.checked q4 q41 _ 817 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q63 q66) :)
     have q71 := fun (q53 : @Not (@Tropic.Good q4 false false (@Tropic.Op.sub q4 q25 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (variance X)) (@Scale.R.val G 0))))) =>
       have q69 := (Tropic.Op.maxComp q4 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (variance X)) (@Scale.R.val G 0)) q26 q53 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) (Tropic.Step.cmp_link _ _ _ _ q63 q66) q69 :)
     have q72 := Tropic.Step.of_zero _ _ true (Classical.byContradiction q71)
     have q73 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q4 q41 19 _ 817 rfl rfl) q72
     have q74 := @Iff.mp (Scale.R.val (variance X) = Scale.R.val (Scale.res G q28 * r)) (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.R.val (variance X)) (q29 * Scale.R.val r))) (@Tropic.Op.eqSub q4 _ _) (@Iff.mp _ _
       (@RTrop.eq G _ _) v)
     have q75 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (@Tropic.spot_intro q4 q41 20 _ 817 rfl rfl) (Tropic.Step.of_zero _ _ true q74)
     have q80 := Tropic.Op.maxY q4 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (variance X)) (@Scale.R.val G 0)) q26
     have q82 := fun (q79 : Tropic.Good q4 true true q27) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) (Tropic.Step.cmp_link _ _ _ _ q63 q66) (Tropic.Step.sign_zero _ q27 q80 q79)
     have q84 := fun (q18 : ¬Tropic.Promo q4 true q27 (q29 * Scale.R.val r)) => have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 14))) (@Tropic.Lin.ofNotPromo q4 q41 q27 _ _ _
       (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 20))) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 19))) q73 _ q76 :);
       have q78 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) _ q77 :); (Tropic.Lin.finish q4 q41 true q27 true (Tropic.Pack.spot (Nat.pow 817 15)) (@Tropic.spot_intro q4 _ 15 q27 817 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 16))
                                                                                                 (Tropic.Pack.spot (Nat.pow 817 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 817 19)) (Tropic.Pack.spot (Nat.pow 817 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 12)))))
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 15)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 817 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                 (Nat.pow 817 20)) (Tropic.Pack.spot (Nat.pow 817 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 18)))))) (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 817 17)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 19))) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 20)))))) q78 0
                                                                                                 (@Tropic.checked q4 q41 _ 817 rfl rfl) q82 :)
     have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
     have q86 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) (Tropic.Step.cmp_link _ _ _ _ q63 q66)
     have q88 := fun (q17 : Tropic.Good q4 false false (Scale.R.val r)) => Tropic.Step.cmp_link _ q55 _ _ q85 q86 (@Tropic.Step.prod_right q4 q29 _ _ rfl q17)
     have q89 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl)
     let q90 := Tropic.Mag.join q4 q14 (Scale.v G)
     have q91 := Tropic.Mag.ofUnit _ _ q90 _ (Tropic.Mag.negUnit _ _ _ q89)
     have q95 := Tropic.Mag.ofUnit _ _ q55 _ (Tropic.Mag.negUnit _ _ _ q89)
     have q98 := fun (q96 : Tropic.Good q4 false false q31) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q96)
     have q102 := @Iff.mp _ (¬Tropic.Cmp q4 q55 q32 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q103 := Tropic.checked q4 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 817 4))))) 817 rfl rfl
     have q105 := fun (q94 : Tropic.Cmp q4 q55 q31 q6) => have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 0 q31 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) q94 q98 (Tropic.Mag.rootMark q4 q55) :);
       have q100 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 0 q31 817 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q95 _ q99) (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q65) q100 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) q102 q66 _ q101 q103 :); (Tropic.Mag.finish _ _ q104 :)
     have q106 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q4 q41 0 q31 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 2 q14 817 rfl rfl) (Tropic.Step.cost_ub _ _ q105) q98 (Tropic.Mag.rootMark q4 q55)
     have q108 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q4 q41 _ (@Tropic.Lin.rscale q4 q41 _ _ (@Tropic.spot_intro q4 q41 5 _ 817 rfl rfl) q6 _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
       (@Tropic.Lin.radd q4 q41 _ _ (@Tropic.spot_intro q4 q41 6 _ 817 rfl rfl) q14 _ (Tropic.spot_intro q4 q41 2 q14 817 rfl rfl) _ _ (@Tropic.spot_intro q4 q41 5 _ 817 rfl rfl) (@Tropic.Op.subRow q4 _ q14)))
     have q110 := Tropic.spot_intro q4 q41 6 (Tropic.Op.sub q4 2 q14) 817 rfl rfl
     have q111 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q14)) (Tropic.Op.leSub q4 2 q14) (Scale.two_le (QS 510000000))
     have q114 := fun (q107 : ¬Tropic.Promo q4 true q6 q14) => have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q41 2 q14 817 rfl rfl) q107 :); have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 817 2))) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 6))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q110 q111) :);
       (Tropic.Lin.finish q4 q41 true q6 true (Tropic.Pack.spot (Nat.pow 817 1)) (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 817 5)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 817 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 6)) (Tropic.Pack.spot (Nat.pow 817 2))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 817 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 6))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q112) 1 (@Tropic.checked q4 q41 _ 817 rfl rfl)
          (Tropic.Step.pos_one q4) :)
     have q115 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114)
     have q118 := fun (q116 : Tropic.Good q4 false false q34) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q116)
     have q127 := fun (q93 : Tropic.Cmp q4 q55 q34 q6) => have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) q93 q118 (Tropic.Mag.rootMark q4 q55) :);
       have q120 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q95 _ q119) (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q41 2 q14 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) big (Tropic.Step.cmp_link _ q55 _ _ q115 q66) q120 :); have q122 := (Tropic.Mag.plus _ _ _ _ q95 _ (Tropic.Mag.plus _ _ _ _ q106 _ q121) :);
       have q123 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 0 q31 817 rfl rfl) _ q122 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q124 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q4 q41 0 q31 817 rfl rfl) q123 :); have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q89) _ q124 :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _
       (Tropic.spot_intro q4 q41 0 q31 817 rfl rfl) q105 q66 _ q125 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); (Tropic.Mag.finish _ _ q126 :)
     have q128 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) (Tropic.Step.cost_ub _ _ q127) q118 (Tropic.Mag.rootMark q4 q55)
     have q131 := fun (q129 : Tropic.Good q4 false false q35) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q129)
     have q135 := Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.cost_ub _ _ q127) q118
     have q146 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q90)
     have q154 := fun (q152 : Tropic.Good q4 false false q29) => Tropic.Step.cmp_link _ q55 _ _ q85 q86 (@Tropic.Step.prod_left q4 q29 _ _ rfl q152)
     have q155 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) (@Scale.R.mod G (Scale.res G q28)) q154 q146
     have q156 := Tropic.Mag.plus _ _ _ _ q155 _ (@Tropic.Mag.plus q4 q41 q90 _ (@Tropic.Mag.weak q4 q41 q90 q55 q25 _ (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) q27 _ (Tropic.spot_intro q4 q41 15 q27 817 rfl rfl)
       (Classical.byContradiction q68) (Tropic.Step.cmp_link _ _ _ _ q63 q66) (Tropic.Mag.twoMark q4 q90)) _ (@Tropic.Mag.weak q4 q41 q90 q55 q27 _ (Tropic.spot_intro q4 q41 15 q27 817 rfl rfl) _ _
       (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) q85 q86 (Tropic.Mag.twoMark q4 q90)))
     have q158 := Tropic.spot_intro q4 q41 11 (Scale.R.val r) 817 rfl rfl
     have q159 := Tropic.checked q4 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 817 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 13))
       (Tropic.Pack.spot (Nat.pow 817 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 13))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 14)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 817 15)))))))) 817 rfl rfl
     have q161 := Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.plus q4 q41 q90 _ (@Tropic.Mag.weak q4 q41 q90 q55 q34 _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl)
       (Tropic.Step.cost_ub _ _ q127) q118 (Tropic.Mag.twoMark q4 q90)) _ (@Tropic.Mag.weak q4 q41 q90 q14 q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q6 _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) m q135
       (@Tropic.Mag.leftMark q4 q90 q14 _ (Tropic.Mag.rootMark q4 q90))))
     have q162 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) _ q161 (@Tropic.checked q4 q41 _ 817 rfl rfl)
     have q163 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) q162
     have q164 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) (Tropic.Step.cost_lb q4 q5) q135 (Tropic.Mag.twoMark q4 q90)
     have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q90 _ q89) _ (Tropic.Mag.plus _ _ _ _ q163 _ q164)
     have q172 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzNeg q4 q41 _ (@Tropic.Lin.radd q4 q41 q9 _ (@Tropic.spot_intro q4 q41 7 q9 817 rfl rfl) q8 _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) q5 _
       (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) (@Tropic.Op.subRow q4 q5 q8)))
     let q175 := Tropic.Mag.join q4 (Scale.v G) q14
     have q176 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q175)
     have q177 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) (And.right (QS_cmp 510000000)) (Tropic.Step.cmp_z _ _ _ _ q65) q176
     have q179 := Tropic.Lin.ofZero _ _ true q38 _ (@Tropic.Lin.rzNeg q4 q41 _ (@Tropic.Lin.radd q4 q41 _ _ (@Tropic.spot_intro q4 q41 25 _ 817 rfl rfl) q38 _ (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) q36 _
       (Tropic.spot_intro q4 q41 21 q36 817 rfl rfl) (@Tropic.Op.subRow q4 q36 q38)))
     have q181 := Tropic.spot_intro q4 q41 25 (Tropic.Op.sub q4 q36 q38) 817 rfl rfl
     have q182 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q36 q38) base_cast)
     have q185 := fun (q178 : ¬Tropic.Cmp q4 q55 q38 q36) => have q180 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q41 21 q36 817 rfl rfl) q178 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 817 21))) q180 (Tropic.Pack.spot (Nat.pow 817 25)) (Tropic.Lin.ofGood _ _ _ q38 _ _ _ q181 q182) :);
       (Tropic.Lin.finish q4 q41 true q38 true (Tropic.Pack.spot (Nat.pow 817 23)) (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 25))
          (Tropic.Pack.spot (Nat.pow 817 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 21))) (Tropic.Pack.spot (Nat.pow 817 25))))
          (Tropic.Lin.plus _ _ _ _ _ q179 _ q183) 0 (@Tropic.checked q4 q41 _ 817 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q26 q38) (@And.left _ _ (@Slack_growth _))) :)
     have q188 := fun (q186 : Tropic.Good q4 false false q38) => @Iff.mp (0 < q38) (¬Tropic.Good q4 true true q38) (Tropic.Op.ltNot q4 q26 q38) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q4 q38 true q186)
     have q189 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q185) q188
     have q190 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q41 21 q36 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 22 q37 817 rfl rfl) _ rfl q189
     have q191 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q177 100) _ (Tropic.Mag.ofUnit _ _ q175 _ q190)
     have q192 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q41 _ _ (@Tropic.Mag.ofUnit q4 q41 _ _ (Tropic.Mag.negUnit _ _ _ q89)) 99) _ q191
     have q194 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q41 28 _ 817 rfl rfl) (Tropic.Mag.rootMark q4 q38)
     have q195 := Tropic.Mag.ofUnit _ _ q38 _ q89
     have q199 := And.right (And.right (And.right (Slack_growth 700000000)))
     have q200 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q39 q32)) (Tropic.Op.eqSub q4 q39 q32) q199
     have q201 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (@Tropic.spot_intro q4 q41 26 _ 817 rfl rfl) (Tropic.Step.of_zero _ _ true q200)
     have q205 := Tropic.Lin.ofZero _ _ true q32 _ (@Tropic.Lin.rzNeg q4 q41 _ (@Tropic.Lin.radd q4 q41 _ _ (@Tropic.spot_intro q4 q41 26 _ 817 rfl rfl) q32 _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) q39 _
       (Tropic.spot_intro q4 q41 27 q39 817 rfl rfl) (@Tropic.Op.subRow q4 q39 q32)))
     have q207 := Tropic.spot_intro q4 q41 26 (Tropic.Op.sub q4 q39 q32) 817 rfl rfl
     have q208 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ q207 (Tropic.Step.of_zero _ _ false q200)
     have q211 := fun (q204 : ¬Tropic.Promo q4 true q32 q39) => have q206 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q41 27 q39 817 rfl rfl) q204 :); have q209 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 817 27))) q206 (Tropic.Pack.spot (Nat.pow 817 26)) q208 :); (Tropic.Lin.finish q4 q41 true q32 true (Tropic.Pack.spot (Nat.pow 817 4)) (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 26)) (Tropic.Pack.spot (Nat.pow 817 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 817 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 27))) (Tropic.Pack.spot (Nat.pow 817 26))))
                                                                               (Tropic.Lin.plus _ _ _ _ _ q205 _ q209) 0 (@Tropic.checked q4 q41 _ 817 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 q26 q32) (@And.left _ _ (@Q_large _))) :)
     have q212 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q211)
     have q214 := fun (q197 : ¬Tropic.Cmp q4 q55 q39 q32) => have q198 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) q197 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 817 4))) q198 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 26))) q201 :); have q203 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q41 _ q39 _ (@Tropic.Lin.radd q4 q41 _ _
       (@Tropic.spot_intro q4 q41 26 _ 817 rfl rfl) q32 _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) q39 _ (Tropic.spot_intro q4 q41 27 q39 817 rfl rfl) (@Tropic.Op.subRow q4 q39 q32))) _ q202 :);
       (Tropic.Lin.finish q4 q41 true q39 true (Tropic.Pack.spot (Nat.pow 817 27)) (Tropic.spot_intro q4 q41 27 q39 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 26)) (Tropic.Pack.spot
          (Nat.pow 817 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 26))))) q203 0
          (@Tropic.checked q4 q41 _ 817 rfl rfl) q212 :)
     have q215 := @Nat.le_of_ble_eq_true (Nat.succ 0) 700000000 rfl
     have q216 := @Iff.mp _ (¬Tropic.Cmp q4 q38 q39 q6) (@Iff.refl _) (Slack_gap q215)
     have q217 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 27 q39 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) (Classical.byContradiction q214) (Tropic.Step.cmp_z _ _ _ _ q216) (Tropic.Mag.twoMark q4 q38)
     have q220 := Tropic.checked q4 q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 23)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 817 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 27)))))))) 817 rfl rfl
     have q222 := fun (q193 : Tropic.Cmp q4 q55 q32 q38) => have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) q193 (Tropic.Step.cmp_z _ _ _ _ q65)
       (Tropic.Mag.twoMark q4 q38) :); have q218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q41 q38 q55 q38 _ (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) _ _ (@Tropic.spot_intro q4 q41 28 _ 817 rfl rfl)
       (@Tropic.Step.cost_lb q4 q38) q188 (@Tropic.Mag.twoMark q4 q38)) _ (Tropic.Mag.plus _ _ _ _ q196 _ q217) :); have q219 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q195 _ q194) _ q218 :);
       have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 27 q39 817 rfl rfl) q216 q66 _ q219 q220 :); (Tropic.Mag.finish _ _ q221 :)
     have q223 := Tropic.Mag.strong _ _ q175 _ _ _ (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) q222 q188
     have q226 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q36 q38) base_cast)
     have q232 := fun (q229 : Tropic.Good q4 true true q36) => have q230 := (Tropic.Step.sign_zero q4 q36 (trop_hnatCast (SlackN 700000000)) q229 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q185) q188 q230 :)
     have q234 := fun (q224 : ¬Tropic.Cmp q4 q55 q36 q38) => have q225 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) q224 :); have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 817 23))) q225 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 25))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q181 q226) :); have q228 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q41 _ q36 _
       (@Tropic.Lin.radd q4 q41 _ _ q181 q38 _ (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) q36 _ (Tropic.spot_intro q4 q41 21 q36 817 rfl rfl) (@Tropic.Op.subRow q4 q36 q38))) _ q227 :);
       (Tropic.Lin.finish q4 q41 true q36 true (Tropic.Pack.spot (Nat.pow 817 21)) (Tropic.spot_intro q4 q41 21 q36 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 25)) (Tropic.Pack.spot
          (Nat.pow 817 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 25))))) q228 0
          (@Tropic.checked q4 q41 _ 817 rfl rfl) q232 :)
     have q235 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 21 q36 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) (Classical.byContradiction q234) q189 (Tropic.Mag.twoMark q4 q175)
     have q238 := Tropic.spot_intro q4 q41 29 (Tropic.Op.sub q4 q28 q37) 817 rfl rfl
     have q239 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q28 q37) cols_cast)
     have q244 := Tropic.Lin.ofZero _ _ true q37 _ (@Tropic.Lin.rzNeg q4 q41 _ (@Tropic.Lin.radd q4 q41 _ _ q238 q37 _ (Tropic.spot_intro q4 q41 22 q37 817 rfl rfl) q28 _ (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl)
       (@Tropic.Op.subRow q4 q28 q37)))
     have q246 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q28 q37) cols_cast)
     have q250 := fun (q248 : Tropic.Good q4 true true q37) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q185) q188 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q36 q37 99 rfl) (@Tropic.Step.sign_zero q4 q37
       (@Tropic.Step.pow_even q4 q36 q37 50 rfl) q248))
     have q252 := fun (q243 : ¬Tropic.Cmp q4 q55 q37 q28) => have q245 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl) q243 :); have q247 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 817 24))) q245 (Tropic.Pack.spot (Nat.pow 817 29)) (Tropic.Lin.ofGood _ _ _ q37 _ _ _ q238 q246) :);
       (Tropic.Lin.finish q4 q41 true q37 true (Tropic.Pack.spot (Nat.pow 817 22)) (Tropic.spot_intro q4 q41 22 q37 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 29))
          (Tropic.Pack.spot (Nat.pow 817 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 24))) (Tropic.Pack.spot (Nat.pow 817 29))))
          (Tropic.Lin.plus _ _ _ _ _ q244 _ q247) 0 (@Tropic.checked q4 q41 _ 817 rfl rfl) q250 :)
     have q255 := fun (q253 : Tropic.Good q4 false false q37) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q185) q188 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q36 q37 99 rfl) q253)
     have q258 := fun (q242 : Tropic.Good q4 true true q28) => have q256 := (Tropic.Step.sign_zero q4 q28 (trop_hnatCast cols) q242 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q255 q256 :)
     have q260 := fun (q236 : ¬Tropic.Cmp q4 q55 q28 q37) => have q237 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q41 22 q37 817 rfl rfl) q236 :); have q240 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 817 22))) q237 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 29))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q238 q239) :); have q241 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q41 _ q28 _
       (@Tropic.Lin.radd q4 q41 _ _ (@Tropic.spot_intro q4 q41 29 _ 817 rfl rfl) q37 _ (Tropic.spot_intro q4 q41 22 q37 817 rfl rfl) q28 _ (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl) (@Tropic.Op.subRow q4 q28 q37))) _ q240 :);
       (Tropic.Lin.finish q4 q41 true q28 true (Tropic.Pack.spot (Nat.pow 817 24)) (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 29)) (Tropic.Pack.spot
          (Nat.pow 817 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 29))))) q241 0
          (@Tropic.checked q4 q41 _ 817 rfl rfl) q258 :)
     have q261 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q255
     have q262 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 22 q37 817 rfl rfl) (Classical.byContradiction q260) q261 (Tropic.Mag.twoMark q4 q175)
     have q263 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q235 100) _ q262
     have q264 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q223 100) _ q263
     have q266 := Tropic.Mag.ofUnit _ _ q175 _ (Tropic.Mag.negUnit _ _ _ q89)
     have q270 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q175)
     have q271 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) (@Scale.R.mod G (Scale.res G q28)) q154 q270
     have q272 := Tropic.Mag.plus _ _ _ _ q271 _ (@Tropic.Mag.plus q4 q41 q175 _ (@Tropic.Mag.weak q4 q41 q175 q55 q25 _ (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) q27 _ (Tropic.spot_intro q4 q41 15 q27 817 rfl rfl)
       (Classical.byContradiction q68) (Tropic.Step.cmp_link _ _ _ _ q63 q66) (Tropic.Mag.twoMark q4 q175)) _ (@Tropic.Mag.weak q4 q41 q175 q55 q27 _ (Tropic.spot_intro q4 q41 15 q27 817 rfl rfl) _ _
       (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) q85 q86 (Tropic.Mag.twoMark q4 q175)))
     have q280 := Tropic.Lin.ofZero _ _ false q29 _ (@Tropic.Lin.rzNeg q4 q41 _ (@Tropic.Lin.radd q4 q41 q40 _ (Tropic.spot_intro q4 q41 30 q40 817 rfl rfl) q29 _ (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) q28 _
       (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl) (@Tropic.Op.subRow q4 q28 q29)))
     have q282 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q89)
     have q283 := Tropic.Mag.plus _ _ _ _ q282 _ (@Tropic.Mag.plus q4 q41 q14 _ (@Tropic.Mag.weak q4 q41 q14 q55 q34 _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl)
       (Tropic.Step.cost_ub _ _ q127) q118 (@Tropic.Mag.twoMark q4 q14)) _ (@Tropic.Mag.weak q4 q41 q14 q14 q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q6 _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) m q135
       (@Tropic.Mag.rootMark q4 q14)))
     have q284 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) _ q283 (@Tropic.checked q4 q41 _ 817 rfl rfl)
     have q285 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) q284
     have q286 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) (Tropic.Step.cost_lb q4 q5) q135 (Tropic.Mag.twoMark q4 q14)
     have q291 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q41 q14 _ (@Tropic.Mag.weak q4 q41 q14 q14 q32 _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) q6 _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) (And.right (QS_cmp 510000000))
       (Tropic.Step.cmp_z _ _ _ _ q65) (@Tropic.Mag.rootMark q4 q14)) 100) _ (@Tropic.Mag.ofUnit q4 q41 q14 _ q190)
     have q292 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q41 q14 _ (@Tropic.Mag.ofMul q4 q41 q29 _ (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) _ _ q158 _ _ (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) rfl
       (@Tropic.Step.cmp_link q4 q55 q27 _ q85 q86))) _ q291
     have q293 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q41 q14 _ (@Tropic.Mag.strong q4 q41 q14 q55 q38 _ (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) q32 _ (Tropic.spot_intro q4 q41 4 q32 817 rfl rfl) q222 q188) 100) _
       (@Tropic.Mag.plus q4 q41 q14 _ (@Tropic.Mag.weak q4 q41 q14 q55 q25 _ (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) q27 _ (Tropic.spot_intro q4 q41 15 q27 817 rfl rfl) (Classical.byContradiction q68)
       (Tropic.Step.cmp_link _ _ _ _ q63 q66) (Tropic.Mag.twoMark q4 q14)) _ (@Tropic.Mag.weak q4 q41 q14 q55 q27 _ (Tropic.spot_intro q4 q41 15 q27 817 rfl rfl) _ _ (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) q85 q86
       (Tropic.Mag.twoMark q4 q14)))
     have q305 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) _ (@Tropic.Mag.plus q4 q41 q175 _ q266 _ (@Tropic.Mag.plus q4 q41 q175 _ (@Tropic.Mag.weak q4 q41 q175 q55 q34 _
       (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) (Tropic.Step.cost_ub _ _ q127) q118 (Tropic.Mag.twoMark q4 q175)) _ (@Tropic.Mag.weak q4 q41 q175 q14 q5 _
       (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q6 _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) m q135 q176))) (@Tropic.checked q4 q41 _ 817 rfl rfl)
     have q306 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) q305
     have q307 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) (Tropic.Step.cost_lb q4 q5) q135 (Tropic.Mag.twoMark q4 q175)
     have q312 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 15 q27 817 rfl rfl) (Classical.byContradiction q68) (Tropic.Step.cmp_link _ _ _ _ q63 q66)
       (Tropic.Mag.twoMark q4 q175)
     have q313 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q41 q175 _ (@Tropic.Mag.ofMul q4 q41 q29 _ (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) _ _ q158 _ _ (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) rfl
       (@Tropic.Step.cmp_link q4 q55 q27 _ q85 q86))) _ q312
     have q327 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q89)
     have q328 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl)
     have q339 := fun (q336 : Tropic.Good q4 true true q5) => have q337 := (Tropic.Step.sign_zero q4 q5 (trop_hnatCast (Clock.q c)) q336 :); (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.cost_ub _ _ q127) q118 q337 :)
     have q343 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl)
     have q349 := Tropic.Mag.plus _ _ _ _ q327 _ (@Tropic.Mag.plus q4 q41 _ _ (@Tropic.Mag.weak q4 q41 _ q55 q31 _ (Tropic.spot_intro q4 q41 0 q31 817 rfl rfl) q14 _ (Tropic.spot_intro q4 q41 2 q14 817 rfl rfl)
       (Tropic.Step.cost_ub _ _ q105) q98 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q41 _ _ q14 _ (Tropic.spot_intro q4 q41 2 q14 817 rfl rfl) q6 _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) coarse
       (Tropic.Step.cmp_link _ q55 _ _ q115 q66) (@Tropic.Mag.rootMark q4 _)))
     have q350 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 0 q31 817 rfl rfl) _ q349 (@Tropic.checked q4 q41 _ 817 rfl rfl)
     have q351 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) m q135 q350
     have q353 := fun (q1 : ¬¬Scale.Tiny (QS 510000000) (Scale.R.val r)) => have q15 := (fun (q13 : ¬¬Grow q14 1 (Scale.R.val r)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q16 := (@Iff.mp _ (¬Tropic.Cmp q4 q14 q6 (Scale.R.val r))
       (@Iff.refl _) (Classical.byContradiction q15) :); have q304 := (Tropic.Mag.strong _ _ q175 _ _ _ q158 _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) q16 q88 :); have q331 := (fun (q11 : Tropic.Promo q4 true q5 q8) =>
       have q136 := (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q11) q135 :); have q137 := (Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl)
       (Tropic.Step.cost_lb q4 q8) q136 (Tropic.Mag.rootMark q4 q55) :); have q138 := (Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q11) q135 (Tropic.Mag.rootMark q4 q55) :); have q144 := (fun (q92 : Tropic.Cmp q4 q55 q35 q6) => have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) _ _
       (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) q92 q131 (Tropic.Mag.rootMark q4 q55) :); have q133 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q95 _ q132)
       (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q134 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) q133 :); have q139 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q128 _ q134) _
       (Tropic.Mag.plus _ _ _ _ q137 _ q138) :); have q140 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) _ q139 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q141 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) q140 :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q55 _ q89) _ q141 :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _
       (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) q127 q66 _ q142 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :) :); have q145 := (Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) _ _
       (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) (Tropic.Step.cost_ub _ _ q144) q131 (Tropic.Mag.twoMark q4 q90) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) _ _
       (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) (@Scale.R.mod G (Scale.res G q5)) q136 q146 :); have q148 := (Tropic.Mag.plus _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q145 _ q147) :); have q149 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) _ q148 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _
       (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) q63 q66 q149 :); have q151 := (Tropic.Mag.plus _ _ _ _ q150 _ (@Tropic.Mag.ofUnit q4 q41 q90 _ (@Tropic.Mag.ofMul q4 q41 q29 _ (@Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) _ _
       (@Tropic.spot_intro q4 q41 11 _ 817 rfl rfl) _ _ (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q55 q27 _ q85 q86))) :); have q157 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q91 _ q151) _ q156 :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ q158 _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) q16 q88 _ q157 q159 :); have q168 := (fun (q12 : ¬Tropic.Cmp q4 (Scale.v G) q5 q6) =>
       have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q12 q66 _ q165 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q160 q166) :) :); have q169 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q168) :); have q170 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q9) (@Iff.refl _) q169 :);
       have q320 := (fun (q173 : Tropic.Cmp q4 q55 q8 q5) => have q267 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) _ (@Tropic.Mag.plus q4 q41 q175 _ (@Tropic.Mag.plus q4 q41 q175 _ q266 _
       (@Tropic.Mag.weak q4 q41 q175 q14 q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q6 _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) m q135 q176)) _ (@Tropic.Mag.plus q4 q41 q175 _ (@Tropic.Mag.weak q4 q41 q175 q55 q35 _
       (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) q8 _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) (Tropic.Step.cost_ub _ _ q144) q131 (Tropic.Mag.twoMark q4 q175)) _ (@Tropic.Mag.weak q4 q41 q175 q55 q8 _
       (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q173 q136 (Tropic.Mag.twoMark q4 q175)))) (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q268 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) q63 q66 q267 :); have q269 := (Tropic.Mag.plus _ _ _ _ q268 _ (@Tropic.Mag.ofUnit q4 q41 q175 _ (@Tropic.Mag.ofMul q4 q41 q29 _
       (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) _ _ q158 _ _ (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q55 q27 _ q85 q86))) :); have q273 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q266 _ q269) _ q272 :); have q274 := (Tropic.Mag.forceOut _ _ _ _ _ _ q158 _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) q16 q88 _ q273 q159 :); have q276 := (fun (q174 : ¬Tropic.Cmp q4
       (Scale.v G) q28 q6) => have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl) q174 q66 _ (Tropic.Mag.plus _ _ _ _ q192 _ q264)
       (@Tropic.checked q4 q41 _ 817 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q265 q274) :) :); have q277 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q28) (Classical.byContradiction q276) :); have q278 := (@Iff.mp _
       (¬Tropic.Cmp q4 (Scale.v G) q6 q40) (@Iff.refl _) q277 :); have q287 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q285 _ q286) _ (@Tropic.Mag.plus q4 q41 q14 _ (@Tropic.Mag.weak q4 q41 q14 q55 q35 _
       (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) q8 _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) (Tropic.Step.cost_ub _ _ q144) q131 (Tropic.Mag.twoMark q4 q14)) _ (@Tropic.Mag.weak q4 q41 q14 q55 q8 _
       (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q173 q136 (Tropic.Mag.twoMark q4 q14))) :); have q288 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) _ q287 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q289 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _
       (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) q63 q66 q288 :); have q290 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q282 100) _ q289 :); have q297 := (fun (q281 : Tropic.Cmp q4 q55 q29 q28) =>
       have q294 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q4 q41 q14 _ (@Tropic.Mag.times q4 q41 q14 _ (@Tropic.Mag.weak q4 q41 q14 q55 q36 _ (Tropic.spot_intro q4 q41 21 q36 817 rfl rfl) q38 _
       (Tropic.spot_intro q4 q41 23 q38 817 rfl rfl) (Classical.byContradiction q234) q189 (Tropic.Mag.twoMark q4 q14)) 100) _ (@Tropic.Mag.plus q4 q41 q14 _ (@Tropic.Mag.weak q4 q41 q14 q55 q29 _
       (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) q28 _ (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl) q281 q154 (Tropic.Mag.twoMark q4 q14)) _ (@Tropic.Mag.weak q4 q41 q14 q55 q28 _ (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl) q37 _
       (Tropic.spot_intro q4 q41 22 q37 817 rfl rfl) (Classical.byContradiction q260) q261 (Tropic.Mag.twoMark q4 q14)))) :); have q295 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q290 _ q292) _ q294 :);
       have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _ q158 _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) q16 q88 _ q295 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); (Tropic.Mag.finish _ _ q296 :) :);
       have q298 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q41 24 q28 817 rfl rfl) q297 :); have q302 := (fun (q279 : ¬Tropic.Cmp q4 q55 q29 q40) => have q299 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q4 q41 30 q40 817 rfl rfl) q279 :); have q300 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 24))) q298 (Tropic.Pack.spot (Nat.pow 817 30)) q299 :);
       (Tropic.Lin.finish q4 q41 false q29 true (Tropic.Pack.spot (Nat.pow 817 13)) (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 30))
       (Tropic.Pack.spot (Nat.pow 817 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 24))) (Tropic.Pack.spot (Nat.pow 817 30))))
       (Tropic.Lin.plus _ _ _ _ _ q280 _ q300) 0 (@Tropic.checked q4 q41 _ 817 rfl rfl) q154 :) :); have q303 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q302) q154 :); have q308 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q306 _ q307) _ (@Tropic.Mag.plus q4 q41 q175 _ (@Tropic.Mag.weak q4 q41 q175 q55 q35 _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) q8 _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl)
       (Tropic.Step.cost_ub _ _ q144) q131 (Tropic.Mag.twoMark q4 q175)) _ (@Tropic.Mag.weak q4 q41 q175 q55 q8 _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q173 q136
       (Tropic.Mag.twoMark q4 q175))) :); have q309 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) _ q308 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q310 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 12 q25 817 rfl rfl) q63 q66 q309 :); have q311 := (Tropic.Mag.plus _ _ _ _ q266 _ (Tropic.Mag.plus _ _ _ _ q304 _ q310) :);
       have q314 := (Tropic.Mag.plus _ _ _ _ q313 _ (@Tropic.Mag.plus q4 q41 q175 _ (@Tropic.Mag.weak q4 q41 q175 q55 q27 _ (Tropic.spot_intro q4 q41 15 q27 817 rfl rfl) _ _ (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) q85 q86
       (Tropic.Mag.twoMark q4 q175)) _ (@Tropic.Mag.weak q4 q41 q175 q55 q29 _ (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) q40 _ (Tropic.spot_intro q4 q41 30 q40 817 rfl rfl) (Classical.byContradiction q302) q154
       (Tropic.Mag.twoMark q4 q175))) :); have q315 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q41 30 q40 817 rfl rfl) _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) q278 q303 _ (Tropic.Mag.plus _ _ _ _ q311 _ q314)
       (@Tropic.checked q4 q41 _ 817 rfl rfl) :); have q316 := (Tropic.Mag.plus _ _ _ _ q310 _ (@Tropic.Mag.ofUnit q4 q41 q175 _ (@Tropic.Mag.ofMul q4 q41 q29 _ (Tropic.spot_intro q4 q41 13 q29 817 rfl rfl) _ _ q158 _ _
       (@Tropic.spot_intro q4 q41 14 _ 817 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q55 q27 _ q85 q86))) :); have q317 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q266 _ q316) _ q272 :);
       have q318 := (Tropic.Mag.forceOut _ _ _ _ _ _ q158 _ _ (Tropic.spot_intro q4 q41 1 q6 817 rfl rfl) q16 q88 _ q317 q159 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q315 q318) :) :);
       have q321 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q320 :); have q325 := (fun (q171 : ¬Tropic.Promo q4 false q8 q9) => have q322 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q4 q41 7 q9 817 rfl rfl) q171 :); have q323 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 3))) q321 (Tropic.Pack.spot (Nat.pow 817 7)) q322 :); (Tropic.Lin.finish q4 q41 true q8 true
       (Tropic.Pack.spot (Nat.pow 817 9)) (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 7)) (Tropic.Pack.spot (Nat.pow 817 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 3))) (Tropic.Pack.spot (Nat.pow 817 7)))) (Tropic.Lin.plus _ _ _ _ _ q172 _ q323) 0
       (@Tropic.checked q4 q41 _ 817 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q11) :) :); have q326 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q325) :); have q329 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q327 _ q328) _ (@Tropic.Mag.plus q4 q41 _ _ (@Tropic.Mag.weak q4 q41 _ q55 q35 _ (Tropic.spot_intro q4 q41 10 q35 817 rfl rfl) q8 _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl)
       (Tropic.Step.cost_ub _ _ q144) q131 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q41 _ q55 q8 _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) q9 _ (Tropic.spot_intro q4 q41 7 q9 817 rfl rfl) q326 q136
       (@Tropic.Mag.twoMark q4 _))) :); have q330 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 7 q9 817 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 q6 817 rfl rfl) q170 (Tropic.Step.cmp_link _ q55 _ _ q326 q136) _ q329
       (@Tropic.checked q4 q41 _ 817 rfl rfl) :); (Tropic.Mag.finish _ _ q330 :) :); have q332 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q41 9 q8 817 rfl rfl) q331 :); have q341 := (fun
       (q10 : ¬Tropic.Promo q4 true q5 q9) => have q333 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q41 7 q9 817 rfl rfl) q10 :); have q334 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 817 9))) q332 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 7))) q333 :); have q335 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q5 _ (@Tropic.Lin.radd q4 _ q9 _ (@Tropic.spot_intro q4 _ 7 q9 817 rfl rfl) q8 _
       (@Tropic.spot_intro q4 _ 9 q8 817 rfl rfl) q5 _ (@Tropic.spot_intro q4 _ 3 q5 817 rfl rfl) (@Tropic.Op.subRow q4 q5 q8))) _ q334 :); (Tropic.Lin.finish q4 q41 true q5 true (Tropic.Pack.spot (Nat.pow 817 3))
       (@Tropic.spot_intro q4 _ 3 q5 817 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 817 7)) (Tropic.Pack.spot (Nat.pow 817 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 3))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 817 7))))) q335 0 (@Tropic.checked q4 q41 _ 817 rfl rfl) q339 :) :); have q342 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q341) :); have q344 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q327 _ q343) _ (@Tropic.Mag.plus q4 q41 _ _ (@Tropic.Mag.weak q4 q41 _ q55 q34 _ (Tropic.spot_intro q4 q41 8 q34 817 rfl rfl) q5 _
       (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) (Tropic.Step.cost_ub _ _ q127) q118 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q41 _ q55 q5 _ (Tropic.spot_intro q4 q41 3 q5 817 rfl rfl) q9 _
       (Tropic.spot_intro q4 q41 7 q9 817 rfl rfl) q342 q135 (@Tropic.Mag.twoMark q4 _))) :); have q346 := (fun (q7 : ¬Tropic.Cmp q4 (Scale.v G) q6 q9) => have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q4 _ 7 q9 817 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 q6 817 rfl rfl) q7 (Tropic.Step.cmp_link _ q55 _ _ q342 q135) _ q344 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); (Tropic.Mag.finish _ _ q345 :) :);
       have q348 := (fun (q2 : Tropic.Cmp q4 (Scale.v G) q5 q6) => @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q5) q2) (Classical.byContradiction q346) :);
       have q352 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 817 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 817 rfl rfl) q348 q66 _ q351 (@Tropic.checked q4 q41 _ 817 rfl rfl) :); (Tropic.Mag.finish _ _ q352 :)
     exact Classical.byContradiction q353)
  have h : ravg (fun z => cost X (gen i f z)) ≤ 100 * (G.res cols * r) / G.res steps := by
    rw [e, ← v, le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Hy ℝ) := hnatCast steps
                                 let q3 := Scale.res G q2
                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                 let q7 := Tropic.Step.one q6
                                 let q9 := Slack 700000000
                                 have q11 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Slack_growth _))
                                   (Tropic.Step.of_zero q6 q9 true q8)
                                 have q12 := Tropic.Step.cmp_link q6 (Scale.v root) q9 q7 (@And.right _ _ (@SlackS_cmp _)) q11
                                 let q13 := q2 - Scale.R.val q3
                                 let q14 := Tropic.Step.cost q6 (hnatCast base)
                                 let q15 : (Hy ℝ) := hnatCast cols
                                 let q16 := q15 ^ 11
                                 let q17 : (Hy ℝ) := hnatCast base ^ 100
                                 let q18 := Tropic.Step.cost q6 (Scale.v root)
                                 have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q20 : (Tropic.Basis q6) := { base := 4453, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => q14) fun h =>
                                                                    hnatCast base)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q15) fun h => q16) (Tropic.fork q6 6 (fun h => q17) (Tropic.fork q6 7 (fun h => q2) fun h =>
                                                                    Tropic.Op.sub q6 q15 q17)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 (hnatCast base) q9) fun h => q9) (Tropic.fork q6 11
                                   (fun h => Tropic.Op.sub q6 q2 q16) fun h => q18)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Scale.v root) fun h => 2) (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 2 (Scale.v root))
                                   (Tropic.fork q6 16 (fun h => Tropic.Step.cost q6 q9) fun h => Scale.R.val q3)))) }
                                 have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl)
                                 have q22 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q21)
                                 have q23 := Tropic.spot_intro q6 q20 3 (hnatCast base) 4453 rfl rfl
                                 let q25 := Tropic.Step.two q6
                                 have q26 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 9 _ 4453 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 10 q9 4453 rfl rfl) _ _ q23
                                   (@Tropic.Op.subRow q6 _ q9)))
                                 have q27 := Tropic.spot_intro q6 q20 9 (Tropic.Op.sub q6 (hnatCast base) q9) 4453 rfl rfl
                                 have q28 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) base_cast)
                                 have q31 := fun (q24 : ¬Tropic.Cmp q6 q25 q9 (hnatCast base)) => have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q23 q24)
                                   (Tropic.Pack.spot (Nat.pow 4453 9)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 q28) :);
                                   (Tropic.Lin.finish q6 q20 true q9 true (Tropic.Pack.spot (Nat.pow 4453 10)) (Tropic.spot_intro q6 q20 10 q9 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 4453 9)) (Tropic.Pack.spot (Nat.pow 4453 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 4453 3))) (Tropic.Pack.spot (Nat.pow 4453 9)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q6 q20 _ 4453 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9)
                                   (@And.left _ _ (@Slack_growth _))) :)
                                 have q32 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q11
                                 have q33 := Tropic.spot_intro q6 q20 13 (Scale.v root) 4453 rfl rfl
                                 have q35 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q20 _ (@Tropic.Lin.rscale q6 q20 _ _ (@Tropic.spot_intro q6 q20 14 _ 4453 rfl rfl) q7 _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) 1 2
                                   (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 15 _ 4453 rfl rfl) _ _ q33 _ _ (@Tropic.spot_intro q6 q20 14 _ 4453 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                 have q36 := Tropic.spot_intro q6 q20 15 (Tropic.Op.sub q6 2 (Scale.v root)) 4453 rfl rfl
                                 have q37 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v root))) (Tropic.Op.leSub q6 2 (Scale.v root)) (Scale.two_le (SlackS 700000000))
                                 have q40 := fun (q34 : ¬Tropic.Promo q6 true q7 (Scale.v root)) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q34)
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 15))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q36 q37) :);
                                   (Tropic.Lin.finish q6 q20 true q7 true (Tropic.Pack.spot (Nat.pow 4453 1)) (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 4453 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4453 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 15))
                                      (Tropic.Pack.spot (Nat.pow 4453 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 13))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 4453 15))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 1 (@Tropic.checked q6 q20 _ 4453 rfl rfl) (Tropic.Step.pos_one q6) :)
                                 have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
                                 have q42 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) u (Tropic.Step.cmp_link _ q25 _ _ q41 q12) (Tropic.Mag.rootMark q6 (Scale.v G))
                                 have q45 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q9 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                 have q46 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q21)
                                 have q51 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ q21
                                 have q53 := fun (q44 : Tropic.Cmp q6 q25 (Tropic.Step.cost q6 q9) q7) => have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.weak q6 q20 _ q25 _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) q7 _
                                   (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) q44 (@Tropic.Step.cmp_link q6 q25 q9 _ (@Tropic.Step.cost_lb q6 q9) q11) (@Tropic.Mag.twoMark q6 _)) :); have q48 := (Tropic.Mag.forceMark _ _ _ _ _
                                   (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) _ q47 (@Tropic.checked q6 q20 _ 4453 rfl rfl) :); have q49 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) q48 :);
                                   have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q6 q20 _ q25 q9 _ (Tropic.spot_intro q6 q20 10 q9 4453 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl)
                                   (@Tropic.Step.cost_lb q6 q9) q11 (@Tropic.Mag.twoMark q6 _)) :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q20 10 q9 4453 rfl rfl) q45 q12 _ (Tropic.Mag.plus _ _ _ _ q51 _ q50) (@Tropic.checked q6 q20 _ 4453 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :)
                                 have q54 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q21)
                                 have q57 := fun (q55 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q55)
                                 have q66 := fun (q43 : Tropic.Cmp q6 q25 q18 q7) => have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 12 q18 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) q43 q57
                                   (Tropic.Mag.rootMark q6 q25) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 12 q18 4453 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q54 _ q58) (@Tropic.checked q6 q20 _ 4453 rfl rfl) :);
                                   have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 10 q9 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q11 q59 :);
                                   have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q20 q25 q25 _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 10 q9 4453 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q53)
                                   (@Tropic.Step.cmp_link q6 q25 q9 _ (@Tropic.Step.cost_lb q6 q9) q11) (@Tropic.Mag.rootMark q6 q25)) _ q60 :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) _
                                   (Tropic.Mag.plus _ _ _ _ q54 _ q61) (@Tropic.checked q6 q20 _ 4453 rfl rfl) :); have q63 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) q62 :);
                                   have q64 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q25 _ q21) _ q63 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) _ _
                                   (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) q53 q12 _ q64 (@Tropic.checked q6 q20 _ 4453 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :)
                                 have q67 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 12 q18 4453 rfl rfl) _ _ q33 (Tropic.Step.cost_ub _ _ q66) q57 (Tropic.Mag.twoMark q6 (Scale.v G))
                                 have q68 := Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q42 _ q67)
                                 have q69 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 12 q18 4453 rfl rfl) _ q68 (@Tropic.checked q6 q20 _ 4453 rfl rfl)
                                 have q70 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) (@And.right _ _ root_cmp) q32 q69
                                 have q72 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 8 _ 4453 rfl rfl) q17 _ (Tropic.spot_intro q6 q20 6 q17 4453 rfl rfl) q15 _
                                   (Tropic.spot_intro q6 q20 4 q15 4453 rfl rfl) (@Tropic.Op.subRow q6 q15 q17)))
                                 have q74 := Tropic.spot_intro q6 q20 8 (Tropic.Op.sub q6 q15 q17) 4453 rfl rfl
                                 have q75 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q15 q17) cols_cast)
                                 have q79 := fun (q77 : Tropic.Good q6 true true q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q17 99 rfl)
                                   (@Tropic.Step.sign_zero q6 q17 (@Tropic.Step.pow_even q6 _ q17 50 rfl) q77))
                                 have q81 := fun (q71 : ¬Tropic.Cmp q6 q25 q17 q15) => have q73 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 4 q15 4453 rfl rfl) q71 :); have q76 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 4))) q73 (Tropic.Pack.spot (Nat.pow 4453 8)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q74 q75) :);
                                   (Tropic.Lin.finish q6 q20 true q17 true (Tropic.Pack.spot (Nat.pow 4453 6)) (Tropic.spot_intro q6 q20 6 q17 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 4453 8)) (Tropic.Pack.spot (Nat.pow 4453 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 4)))
                                      (Tropic.Pack.spot (Nat.pow 4453 8)))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q76) 0 (@Tropic.checked q6 q20 _ 4453 rfl rfl) q79 :)
                                 have q84 := fun (q82 : Tropic.Good q6 false false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q11 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q17 99 rfl) q82)
                                 have q85 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q84
                                 have q86 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q20 4 q15 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 q16 4453 rfl rfl) _ rfl q85
                                 have q87 := Tropic.Mag.times _ _ _ _ q70 1100
                                 have q88 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q86
                                 have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q22 1099) _ (Tropic.Mag.plus _ _ _ _ q87 _ q88)
                                 have q92 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q15 q17) cols_cast)
                                 have q96 := Iff.mpr (Tropic.Step.pow_odd q6 q15 q16 5 rfl false) (trop_hnatCast cols)
                                 have q100 := fun (q95 : Tropic.Good q6 true true q15) => have q97 := (Iff.mpr (Tropic.Step.pow_odd q6 q15 q16 5 rfl true) q95 :); have q98 := (@Iff.mp (Tropic.Good q6 false false q16)
                                   (Tropic.Good q6 false false q15) (Tropic.Step.pow_zero_link q6 q15 q16 10 rfl) (Tropic.Step.sign_zero _ _ q96 q97) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q84 q98 :)
                                 have q102 := fun (q90 : ¬Tropic.Cmp q6 q25 q15 q17) => have q91 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 6 q17 4453 rfl rfl) q90 :); have q93 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 6))) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 8))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q74 q92) :); have q94 := (Tropic.Lin.plus _ _ _ _ _
                                   (@Tropic.Lin.ofZero q6 q20 _ q15 _ (@Tropic.Lin.radd q6 q20 _ _ q74 q17 _ (Tropic.spot_intro q6 q20 6 q17 4453 rfl rfl) q15 _ (Tropic.spot_intro q6 q20 4 q15 4453 rfl rfl)
                                   (@Tropic.Op.subRow q6 q15 q17))) _ q93 :); (Tropic.Lin.finish q6 q20 true q15 true (Tropic.Pack.spot (Nat.pow 4453 4)) (Tropic.spot_intro q6 q20 4 q15 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 8)) (Tropic.Pack.spot (Nat.pow 4453 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 4))))
                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 8))))) q94 0
                                                                                 (@Tropic.checked q6 q20 _ 4453 rfl rfl) q100 :)
                                 have q103 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 4 q15 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q20 6 q17 4453 rfl rfl) (Classical.byContradiction q102) q85 (Tropic.Mag.twoMark q6
                                   (Scale.v G))
                                 have q106 := Tropic.spot_intro q6 q20 11 (Tropic.Op.sub q6 q2 q16) 4453 rfl rfl
                                 have q107 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q16) steps_cast)
                                 have q112 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ q106 q16 _ (Tropic.spot_intro q6 q20 5 q16 4453 rfl rfl) q2 _
                                   (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl) (@Tropic.Op.subRow q6 q2 q16)))
                                 have q114 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 q16) steps_cast)
                                 have q118 := fun (q116 : Tropic.Good q6 true true q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q84 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q6 q15 q16 10 rfl)
                                   (@Tropic.Step.sign_zero q6 q16 q96 q116))
                                 have q120 := fun (q111 : ¬Tropic.Cmp q6 q25 q16 q2) => have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl) q111 :); have q115 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7))) q113 (Tropic.Pack.spot (Nat.pow 4453 11)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q106 q114) :);
                                   (Tropic.Lin.finish q6 q20 true q16 true (Tropic.Pack.spot (Nat.pow 4453 5)) (Tropic.spot_intro q6 q20 5 q16 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 4453 11)) (Tropic.Pack.spot (Nat.pow 4453 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 4453 7))) (Tropic.Pack.spot (Nat.pow 4453 11)))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q115) 0 (@Tropic.checked q6 q20 _ 4453 rfl rfl) q118 :)
                                 have q123 := fun (q121 : Tropic.Good q6 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q84 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q6 q15 q16 10 rfl) q121)
                                 have q126 := fun (q110 : Tropic.Good q6 true true q2) => have q124 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast steps) q110 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q120) q123 q124 :)
                                 have q128 := fun (q104 : ¬Tropic.Cmp q6 q25 q2 q16) => have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 5 q16 4453 rfl rfl) q104 :); have q108 := (Tropic.Lin.plus _ _ _ _
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5))) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q106 q107) :); have q109 := (Tropic.Lin.plus _ _ _ _ _
                                   (@Tropic.Lin.ofZero q6 q20 _ q2 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 11 _ 4453 rfl rfl) q16 _ (Tropic.spot_intro q6 q20 5 q16 4453 rfl rfl) q2 _
                                   (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl) (@Tropic.Op.subRow q6 q2 q16))) _ q108 :);
                                   (Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 4453 7)) (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 4453 11)) (Tropic.Pack.spot (Nat.pow 4453 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 4453 11))))) q109 0 (@Tropic.checked q6 q20 _ 4453 rfl rfl) q126 :)
                                 have q129 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q120) q123
                                 have q130 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q20 5 q16 4453 rfl rfl) (Classical.byContradiction q128) q129 (Tropic.Mag.twoMark q6
                                   (Scale.v G))
                                 have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q103 11) _ q130
                                 have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q20 _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofPow q6 q20 _ _ q23 q17 _
                                   (Tropic.spot_intro q6 q20 6 q17 4453 rfl rfl) 100 rfl q32)) 11) _ q131
                                 have q134 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q7 4453 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 7 q2 4453 rfl rfl) q4 q12 _
                                   (Tropic.Mag.plus _ _ _ _ q89 _ q132) (@Tropic.checked q6 q20 _ 4453 rfl rfl) :); (Tropic.Mag.finish _ _ q133 :)
                                 have q135 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q134)
                                 have q136 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q13) (@Iff.refl _) q135
                                 have q138 := Tropic.spot_intro q6 q20 17 (Scale.R.val q3) 4453 rfl rfl
                                 have q139 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 0 q13 4453 rfl rfl) _ _ q138 _ _ (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl) (Tropic.Op.subRow q6 q2 (Scale.R.val q3))
                                 have q140 := Tropic.Lin.rzPlus _ _ _ q139 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ q106 q16 _ (Tropic.spot_intro q6 q20 5 q16 4453 rfl rfl) q2 _ (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl)
                                   (@Tropic.Op.subRow q6 q2 q16)))
                                 have q151 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q20 2 q14 4453 rfl rfl)
                                 have q152 := Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.times _ _ _ _ q151 1100)
                                 have q156 := fun (q154 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q154)
                                 have q166 := fun (q153 : Tropic.Cmp q6 q25 q14 q7) => have q157 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q14 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) q153 q156
                                   (Tropic.Mag.rootMark q6 q25) :); have q158 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q14 4453 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q54 _ q157)
                                   (@Tropic.checked q6 q20 _ 4453 rfl rfl) :); have q159 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q14 4453 rfl rfl) q158 :); have q160 := (Tropic.Mag.plus _ _ _ _
                                   (@Tropic.Mag.weak q6 q20 q25 q25 _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 10 q9 4453 rfl rfl) (@Tropic.Step.cost_ub q6 q9 q53) (@Tropic.Step.cmp_link q6 q25 q9 _
                                   (@Tropic.Step.cost_lb q6 q9) q11) (Tropic.Mag.rootMark q6 q25)) _ q159 :); have q161 := (Tropic.Mag.plus _ _ _ _ q160 _ (@Tropic.Mag.plus q6 q20 q25 _ (@Tropic.Mag.weak q6 q20 q25 q25 _ _ q23 q14 _
                                   (Tropic.spot_intro q6 q20 2 q14 4453 rfl rfl) (@Tropic.Step.cost_lb q6 _) q32 (Tropic.Mag.rootMark q6 q25)) _ (@Tropic.Mag.weak q6 q20 q25 q25 q9 _ (Tropic.spot_intro q6 q20 10 q9 4453 rfl rfl) _ _ q23
                                   (Classical.byContradiction q31) q11 (Tropic.Mag.rootMark q6 q25))) :); have q162 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) _ q161
                                   (@Tropic.checked q6 q20 _ 4453 rfl rfl) :); have q163 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) q162 :); have q164 := (Tropic.Mag.plus _ _ _ _
                                   (Tropic.Mag.ofUnit _ _ q25 _ q21) _ q163 :); have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 16 _ 4453 rfl rfl) q53 q12 _ q164
                                   (@Tropic.checked q6 q20 _ 4453 rfl rfl) :); (Tropic.Mag.finish _ _ q165 :)
                                 have q167 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 2 q14 4453 rfl rfl) _ _ q23 (Tropic.Step.cost_ub _ _ q166) q156 (Tropic.Mag.twoMark q6 (Scale.v G))
                                 have q168 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q167 1100) _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.negUnit q6 q20 _ q86))
                                 have q169 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 q20 _ (@Tropic.Mag.ofPow q6 q20 _ _ q23 q17 _ (Tropic.spot_intro q6 q20 6 q17 4453 rfl rfl) 100 rfl q32))
                                 have q170 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q169 11) _ (@Tropic.Mag.times q6 q20 _ _ (@Tropic.Mag.weak q6 q20 _ q25 q17 _ (Tropic.spot_intro q6 q20 6 q17 4453 rfl rfl) q15 _
                                   (Tropic.spot_intro q6 q20 4 q15 4453 rfl rfl) (Classical.byContradiction q81) q84 (Tropic.Mag.twoMark q6 (Scale.v G))) 11)
                                 have q171 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 5 q16 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl) (Classical.byContradiction q120) q123 (Tropic.Mag.twoMark q6
                                   (Scale.v G))
                                 have q177 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 0)) (Tropic.Pack.spot (Nat.pow 4453 17))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 4453 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 0))))) (Tropic.Pack.swap (Tropic.Pack.times
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7))) 1))) 4453 rfl rfl
                                 have q183 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 1))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4453 2)) 1100)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 4453 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 2)))) 1100) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 4453 4)) 11)
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 4453 3)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 6))))) 11) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 4453 6)))) 11)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 4453 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7)))))))) 4453 rfl rfl
                                 have q185 := fun (q1 : ¬0 < q3) => have q143 := (fun (q141 : ¬Tropic.Good q6 true true (Scale.R.val q3)) => q1 (@Iff.mpr _ _ (@RTrop.lt G _ q3) (@Iff.mpr _ _ (@Tropic.Op.ltNot q6 _ _) q141)) :);
                                   have q144 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q138 (Classical.byContradiction q143) :); have q145 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q140) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 4453 17))) q144 :); have q149 := (fun (q137 : ¬Tropic.Promo q6 true q16 q13) => have q146 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q13 4453 rfl rfl) q137 :);
                                   have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 0))) q146 (Tropic.Pack.spot (Nat.pow 4453 11)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q106 q114) :);
                                   (Tropic.Lin.finish q6 q20 true q16 true (Tropic.Pack.spot (Nat.pow 4453 5)) (Tropic.spot_intro q6 q20 5 q16 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 4453 0)) (Tropic.Pack.spot (Nat.pow 4453 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 4453 11)) (Tropic.Pack.spot (Nat.pow 4453 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 17))))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 0))) (Tropic.Pack.spot (Nat.pow 4453 11)))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q147) 0 (@Tropic.checked q6 q20 _ 4453 rfl rfl) q118 :) :);
                                   have q150 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q149) :); have q173 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q138 (Classical.byContradiction q143) :); have q179 := (fun
                                   (q172 : ¬Tropic.Cmp q6 q25 q2 q13) => have q174 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 0 q13 4453 rfl rfl) q172 :); have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 4453 17))) q173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 0))) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q2 _ q139) _ q175 :);
                                   (Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 4453 7)) (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 4453 0)) (Tropic.Pack.spot (Nat.pow 4453 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 4453 17))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 4453 0))))) q176 0 q177 q126 :) :); have q180 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q2 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q20 0 q13 4453 rfl rfl)
                                   (Classical.byContradiction q179) q129 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q181 := (Tropic.Mag.plus _ _ _ _ q170 _ (Tropic.Mag.plus _ _ _ _ q171 _ q180) :); have q182 := (Tropic.Mag.plus _ _ _ _
                                   (Tropic.Mag.plus _ _ _ _ q152 _ q168) _ q181 :); have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 0 q13 4453 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q7 4453 rfl rfl) q136
                                   (Tropic.Step.cmp_link _ q25 _ _ q150 q123) _ q182 q183 :); (Tropic.Mag.finish _ _ q184 :)
                                 exact Classical.byContradiction q185)), mul_comm]
    exact edge
  obtain ⟨A,B,D⟩ := split lx i f h
  obtain ⟨a,b,d⟩ := bills r rp
  exact ⟨X,r,coarse,dim,lx,wx,rp,pay,v,
    fun _ => (A _).trans a, fun _ => (B _).trans b, fun _ _ => (D _ _).trans d⟩
