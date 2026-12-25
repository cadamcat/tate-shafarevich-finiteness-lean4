-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Shoal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

abbrev Pool (V : C.Obj) (I : NSA.Obj.{0}) [Testable I] [Nonempty I] (m : G.R) :=
  Shoal V I m × OrderDual (Shoal V I m)

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I]
open Shoal

/-- Track the upper part (score ≥ t) and dually the lower part (score < -t).
Incidence lives in Pool, a modular lattice also satisfying a Fano
inequality given `Two`. -/
def mark (m : G.R) (X : I → V.Flag) (t : ℝˢ) (lx : Legal X) : Pool V I m :=
  (emit (la := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (legal_auto t J)) m (fun i => (X i).cut t), OrderDual.toDual (emit
    (la := by exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J) :) (Plot.app (lx J) a :) :) (legal_auto (-t) J) :)) m (fun i => (X i).cut (-t))))

variable {X Y : I → V.Flag} {m : G.R} {t s : ℝˢ} {lx : Legal X} {ly : Legal Y}

theorem mark_antitone (h : s ≤ t) : mark m X t lx ≤ mark m X s lx := by
  constructor
  · exact emit_mono (fun i => (X i).antitone h)
  · exact emit_mono (fun i => (X i).antitone (neg_le_neg h))

theorem mark_le :
    mark m X t lx ≤ mark m Y s ly ↔
    Small pebble m (ravg fun i => ((X i).cut t).leak ((Y i).cut s)) ∧
    Small pebble m (ravg fun i => ((Y i).cut (-s)).leak ((X i).cut (-t))) := Iff.rfl

theorem mark_disjoint :
    mark m X t lx ⊓ mark m Y s ly ≤ ⊥ ↔
    Small pebble m (ravg fun i => ((X i).cut t ⊓ (Y i).cut s).leak ⊥) ∧
    Small pebble m (ravg fun i => (⊤ : V.Sub).leak ((X i).cut (-t) ⊔ (Y i).cut (-s))) := Iff.rfl

theorem mark_bot :
    mark m X t lx ≤ ⊥ ↔
    Small pebble m (ravg fun i => ((X i).cut t).leak ⊥) ∧
    Small pebble m (ravg fun i => (⊤ : V.Sub).leak ((X i).cut (-t))) := Iff.rfl

theorem leak_low {T : Scale} {v : G.R} (sv : Small T m v)
    {a b : I → V.Sub} (h : (ravg fun i => (a i).leak (b i)) ≤ v)
    (la : Legal a) (lb : Legal b) :
    Small T m (ravg fun i => (a i).leak (b i)) := by
  have n : 0 ≤ ravg fun i => (a i).leak (b i) := by
    (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ Sub.leak (a i) (b i) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        have q1 := @instHFiniteOfTestable _ qi1
        have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
        have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
        have q9 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (Plot.app (@Sub.legal_leak G κ C q4) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q4) :);
          (Plot.app (Plot.app q7 (Plot.app (la q4) q6)) (Plot.app (lb q4) q6) :)
        have q10 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak (a i) (b i)) q9
        have q11 := @instModMassMeasure I G (HDist.unif I)
        have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Sub.leak (a i) (b i)) q10
        have q13 := @instSupportSupp I (HDist.measure (HDist.unif I))
        have q14 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q11 _ q13
        have q15 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q12 True.intro q0)); intro; exact Sub.leak_nonneg ..
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @instHFiniteOfTestable _ qi1
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   have q5 := Tropic.Op.divRow q4 (Scale.R.val v) (Scale.R.val m)
   let q7 := Scale.R.val (ravg fun i => Sub.leak (a i) (b i))
   let q8 := Tropic.Op.inv q4 (Scale.R.val m)
   have q9 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
     q8) fun h => q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) 6 (Tropic.Op.sub q4 q7 (Scale.R.val v)) 13 rfl rfl
   have q10 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 (Scale.R.val v))) (Tropic.Op.leSub q4 q7 (Scale.R.val v)) (@Iff.mp _ _ (@RTrop.le G _ v) h)
   have q11 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3
     (fun h => q8) fun h => q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) 5 (Scale.R.val v) 13 rfl rfl
   have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v T) (Tropic.Step.one q4) (Scale.R.val v / Scale.R.val m)) (@Iff.refl _) sv
   have q18 := @RTrop.le G 0 (ravg fun i => Sub.leak (a i) (b i))
   have q34 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3
     (fun h => q8) fun h => q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) 2 q7 13 rfl rfl
   have q35 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3
     (fun h => q8) fun h => q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) 3 q8 13 rfl rfl
   have q36 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3
     (fun h => q8) fun h => q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) 4 (q7 / Scale.R.val m) 13 rfl rfl
   have q44 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3
     (fun h => q8) fun h => q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) 0 (Scale.R.val v / Scale.R.val m) 13 rfl rfl
   have q45 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3
     (fun h => q8) fun h => q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) 1 (Tropic.Step.one q4) 13 rfl rfl
   have q46 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
     q8) fun h => q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
   have q48 := fun (q1 : ¬Small T m (ravg fun i => Sub.leak (a i) (b i))) => have q16 := (fun (q15 : ¬Tropic.Cmp q4 (Scale.v T) (Tropic.Step.one q4) (q7 / Scale.R.val m)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q22 := (fun
     (q14 : Tropic.Good q4 true true q7) => have q19 := (Tropic.Step.sign_zero _ _ (@Iff.mp _ (Tropic.Good q4 true false q7) q18 n) q14 :); have q20 := (Tropic.Step.prod_left q4 q7 q8 (q7 / Scale.R.val m) (Tropic.Op.divRow q4 q7
     (Scale.R.val m)) q19 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) q20 :) :); have q24 := (fun (q6 : ¬Tropic.Promo q4 true q7 (Scale.R.val v)) => have q12 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q9 q10) :); have q13 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q4 _ _ q7 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 5 _ 13 rfl rfl) q7 _ (@Tropic.spot_intro q4 _ 2 q7 13 rfl rfl) (@Tropic.Op.subRow q4 q7 _))) _ q12 :);
     (Tropic.Lin.finish q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q8)
     fun h => q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q4 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) q13 0 (@Tropic.checked q4 _ _ 13 rfl rfl) q22 :) :); have q25 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24) :); have q28 := (fun
     (q26 : Tropic.Good q4 false false q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Step.prod_left q4 q7 q8 _ (Tropic.Op.divRow q4 q7 (Scale.R.val m)) q26) :);
     have q29 := (Tropic.Step.cmp_link _ (Tropic.Step.two q4) _ _ q25 q28 :); have q32 := (fun (q30 : Tropic.Good q4 false false q8) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17)
     (@Tropic.Step.prod_right q4 q7 q8 _ (Tropic.Op.divRow q4 q7 (Scale.R.val m)) q30) :); have q33 := (Tropic.Step.prod_nz _ (Scale.R.val v) _ (Scale.R.val v / Scale.R.val m) q5 q29 q32 :); have q37 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) :); have q38 := (Tropic.Mag.ofMul _ _ _ _ q34 _ _ q35 _ _ q36 (Tropic.Op.divRow q4 q7 (Scale.R.val m)) q37 :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 1 _ 13 rfl rfl) _ _ q36 (Classical.byContradiction q16) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.rootMark q4 (Scale.v T)) :); have q40 := (Tropic.Mag.ofUnit q4
     ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Scale.R.val v / Scale.R.val m) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q7)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q8) fun h =>
     q7 / Scale.R.val m) (Tropic.fork q4 5 (fun h => Scale.R.val v) fun h => Tropic.Op.sub q4 q7 (Scale.R.val v))) }) (Scale.v T) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q38 :); have q41 := (Tropic.Mag.ofUnit _ _ (Scale.v T) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofMul q4 _ _ _ q11 q8 _ q35 _ _
     (@Tropic.spot_intro q4 _ 0 _ 13 rfl rfl) q5 q33)) :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.weak q4 _ _ _ q7 _ q34 _ _ q11 q25 q28 (@Tropic.Mag.twoMark q4 _)) :); have q43 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q40 _ q39) _ q42 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q45 q17 q33 _ q43 q46 :); (Tropic.Mag.finish _ _ q47 :)
   exact Classical.byContradiction q48)

def strip : ℝˢ := 1/1000

theorem mark_near (h : s + strip ≤ t) (d : Small pebble m (d2 X Y)) :
    mark m X t lx ≤ mark m Y s ly := by
  have v : Small pebble m (1000000*d2 X Y) := by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 qi2
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                  let q5 := Scale.R.val (d2 X Y)
                                                  let q7 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1000000) q5
                                                  have q8 := Tropic.Op.scaleMul q4 1000000 q5 q7 1 1000000 rfl (Tropic.Op.castRow q4 1000000)
                                                  let q9 := Tropic.Step.one q4
                                                  have q10 := Tropic.spot_intro q4 ({ base := 2000003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5 / Scale.R.val m) (Tropic.fork q4 1 (fun h => q9) fun h => q7)) (Tropic.fork q4 3
                                                    (fun h => Tropic.Op.inv q4 (Scale.R.val m)) (Tropic.fork q4 4 (fun h => Scale.R.val (1000000 * d2 X Y) / Scale.R.val m) fun h => q5)) }) 2 q7 2000003 rfl rfl
                                                  have q11 := Tropic.spot_intro q4 ({ base := 2000003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5 / Scale.R.val m) (Tropic.fork q4 1 (fun h => q9) fun h => q7)) (Tropic.fork q4 3
                                                    (fun h => Tropic.Op.inv q4 (Scale.R.val m)) (Tropic.fork q4 4 (fun h => Scale.R.val (1000000 * d2 X Y) / Scale.R.val m) fun h => q5)) }) 5 q5 2000003 rfl rfl
                                                  have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ q8)
                                                  let q19 := Q 5
                                                  have q21 := fun (q18 : Tropic.Good q4 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q4 true true q19) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q19) (@And.left _ _ (@Q_large _))
                                                    (Tropic.Step.of_zero q4 q19 true q18)
                                                  have q22 := Tropic.Step.cmp_link q4 (Scale.v pebble) q19 q9 (@And.right _ _ (@QS_cmp _)) q21
                                                  have q35 := Tropic.spot_intro q4 ({ base := 2000003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5 / Scale.R.val m) (Tropic.fork q4 1 (fun h => q9) fun h => q7)) (Tropic.fork q4 3
                                                    (fun h => Tropic.Op.inv q4 (Scale.R.val m)) (Tropic.fork q4 4 (fun h => Scale.R.val (1000000 * d2 X Y) / Scale.R.val m) fun h => q5)) }) 0 (q5 / Scale.R.val m) 2000003 rfl rfl
                                                  have q36 := Tropic.spot_intro q4 ({ base := 2000003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5 / Scale.R.val m) (Tropic.fork q4 1 (fun h => q9) fun h => q7)) (Tropic.fork q4 3
                                                    (fun h => Tropic.Op.inv q4 (Scale.R.val m)) (Tropic.fork q4 4 (fun h => Scale.R.val (1000000 * d2 X Y) / Scale.R.val m) fun h => q5)) }) 1 q9 2000003 rfl rfl
                                                  have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v pebble) q9 (q5 / Scale.R.val m)) (@Iff.refl _) d
                                                  have q38 := Tropic.checked q4 ({ base := 2000003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5 / Scale.R.val m) (Tropic.fork q4 1 (fun h => q9) fun h => q7)) (Tropic.fork q4 3
                                                    (fun h => Tropic.Op.inv q4 (Scale.R.val m)) (Tropic.fork q4 4 (fun h => Scale.R.val (1000000 * d2 X Y) / Scale.R.val m) fun h => q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 2000003 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000003 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 2000003 2)) (Tropic.Pack.spot (Nat.pow 2000003 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000003 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000003 4))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000003 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000003 5)) (Tropic.Pack.spot
                                                    (Nat.pow 2000003 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000003 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 2000003 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 2000003 2))))))) 2000003 rfl rfl
                                                  have q40 := fun (q1 : ¬Small pebble m (1000000 * d2 X Y)) => have q17 := (fun (q16 : ¬Tropic.Cmp q4 (Scale.v pebble) q9 (Scale.R.val (1000000 * d2 X Y) / Scale.R.val m)) => q1 (@Iff.mpr _ _
                                                    (@Iff.refl _) q16) :); have q24 := (fun (q15 : Tropic.Good q4 false false q7) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q22 (@Tropic.Step.prod_left q4 q7 _ _
                                                    (@Tropic.Op.divRow q4 q7 _) q15) :); have q26 := (fun (q6 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q7 q5) => have q13 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 2000003 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q11 q6) 1000000 :); have q14 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q12) _ q13 :);
                                                    (Tropic.Lin.finish q4 ({ base := 2000003, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5 / Scale.R.val m) (Tropic.fork q4 1 (fun h => q9) fun h => q7)) (Tropic.fork q4 3 (fun h =>
                                                    Tropic.Op.inv q4 (Scale.R.val m)) (Tropic.fork q4 4 (fun h => Scale.R.val (1000000 * d2 X Y) / Scale.R.val m) fun h => q5)) }) false q7 true (Tropic.Pack.spot (Nat.pow 2000003 2))
                                                    (@Tropic.spot_intro q4 _ 2 q7 2000003 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2000003 2)) 1) (Tropic.Pack.swap
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 2000003 5)) 1000000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 2000003 5))) 1000000)) q14 0
                                                    (@Tropic.checked q4 _ _ 2000003 rfl rfl) q24 :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q24 :); have q30 := (fun (q28 : Tropic.Good q4 false false
                                                    (Tropic.Op.inv q4 (Scale.R.val m))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) q22 (@Tropic.Step.prod_right q4 q7 _ _ (@Tropic.Op.divRow q4 q7 _) q28) :);
                                                    have q31 := (Tropic.Step.prod_nz _ q5 _ (q5 / Scale.R.val m) (Tropic.Op.divRow q4 q5 (Scale.R.val m)) q27 q30 :); have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _
                                                    (@Tropic.Mag.ofMul q4 _ q7 _ q10 _ _ (@Tropic.spot_intro q4 _ 3 _ 2000003 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 2000003 rfl rfl) (@Tropic.Op.divRow q4 q7 _)
                                                    (@Tropic.Step.cmp_link q4 _ q9 _ (Classical.byContradiction q17) q22))) _ (@Tropic.Mag.weak q4 _ _ _ q9 _ (@Tropic.spot_intro q4 _ 1 q9 2000003 rfl rfl) _ _
                                                    (@Tropic.spot_intro q4 _ 4 _ 2000003 rfl rfl) (Classical.byContradiction q17) q22 (@Tropic.Mag.rootMark q4 _)) :); have q33 := (Tropic.Mag.ofUnit _ _ (Scale.v pebble) _
                                                    (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofMul q4 _ q5 _ q11 _ _ (@Tropic.spot_intro q4 _ 3 _ 2000003 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 0 _ 2000003 rfl rfl) (Tropic.Op.divRow q4 q5
                                                    (Scale.R.val m)) q31)) :); have q34 := (Tropic.Mag.plus _ _ _ _ q33 _ (@Tropic.Mag.weak q4 _ _ _ q7 _ q10 q5 _ q11 (Classical.byContradiction q26) q24 (@Tropic.Mag.twoMark q4 _)) :);
                                                    have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q35 _ _ q36 q37 q31 _ (Tropic.Mag.plus _ _ _ _ q32 _ q34) q38 :); (Tropic.Mag.finish _ _ q39 :)
                                                  exact Classical.byContradiction q40)
  unfold strip at h
  rw [mark_le]
  constructor <;> refine leak_low (la := by first | exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J) :) (Plot.app (lx J) a :) :)
                                                                                                (legal_auto t J) :) | exact fun I_1 => plot_fun fun J r x a =>
                                                                                                                        (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J) :) (Plot.app (ly J) a :) :) (legal_auto (-s) J) :))
    (lb := by first | exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J) :) (Plot.app (ly J) a :) :)
                                                                  (legal_auto s J) :) | exact fun I_1 => plot_fun fun J r x a => (Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J) :) (Plot.app (lx J) a :) :) (legal_auto
    (-t) J) :)) v ?_ <;>
                                           unfold d2 <;> (first
                                                          | (suffices q0 : ∀ (i : NSA.Obj.El I), Sub.leak ((X i).cut t) ((Y i).cut s) ≤ 1000000 * e (X i) (Y i) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2
                                                                have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Sub.legal_leak G κ C q1) (@legal_auto _ _ _
                                                                  (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app (@Flag.legal_cut G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _
                                                                  (NSA.instAllLegalEl (fixed ℝ)) t q1 :); have q7 := (Plot.app q4 (Plot.app (Plot.app q5 (Plot.app (lx q1) q3)) q6) :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                  (fixed ℝ)) s q1 :); (Plot.app q7 (Plot.app (Plot.app q5 (Plot.app (ly q1) q3)) q8) :)
                                                                have q11 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x =>
                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak ((X i).cut t) ((Y i).cut s)) q10
                                                                have q12 := @instHFiniteOfTestable _ qi1
                                                                let q13 := HDist.measure (HDist.unif I)
                                                                have q14 := @HMeasure.slim_of_testable _ q13 qi1
                                                                have q15 := @instModMassMeasure I G (HDist.unif I)
                                                                have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q13) (fun i => Sub.leak ((X i).cut t) ((Y i).cut s)) q11
                                                                have q22 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El I) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q17 :);
                                                                  have q21 := (Plot.app (Plot.app (@legal_e G κ C q17) q20) (Plot.app (lx q17) q19) :); (Plot.app q21 (Plot.app (ly q17) q19) :)
                                                                have q23 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x =>
                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (Y i)) q22
                                                                have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q13) (fun i => e (X i) (Y i)) q23
                                                                have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                have q26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportSupp I q13)
                                                                have q27 := @Scale.instIsStrictOrderedRingR G
                                                                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q16 (Sums.mul_left _ 1000000 q24) True.intro q0))
                                                          | (suffices q0 : ∀ (i : NSA.Obj.El I), Sub.leak ((Y i).cut (-s)) ((X i).cut (-t)) ≤ 1000000 * e (X i) (Y i) from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1 qi2
                                                                have q10 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Sub.legal_leak G κ C q1) (@legal_auto _ _ _
                                                                  (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app (@Flag.legal_cut G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _
                                                                  (NSA.instAllLegalEl (fixed ℝ)) (-s) q1 :); have q7 := (Plot.app q4 (Plot.app (Plot.app q5 (Plot.app (ly q1) q3)) q6) :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                  (fixed ℝ)) (-t) q1 :); (Plot.app q7 (Plot.app (Plot.app q5 (Plot.app (lx q1) q3)) q8) :)
                                                                have q11 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x =>
                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak ((Y i).cut (-s)) ((X i).cut (-t))) q10
                                                                have q12 := @instHFiniteOfTestable _ qi1
                                                                let q13 := HDist.measure (HDist.unif I)
                                                                have q14 := @HMeasure.slim_of_testable _ q13 qi1
                                                                have q15 := @instModMassMeasure I G (HDist.unif I)
                                                                have q16 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q13) (fun i => Sub.leak ((Y i).cut (-s)) ((X i).cut (-t))) q11
                                                                have q22 := fun (q17 : Probe) (q18 : NSA.Obj.El q17.obj → NSA.Obj.El I) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q17 :);
                                                                  have q21 := (Plot.app (Plot.app (@legal_e G κ C q17) q20) (Plot.app (lx q17) q19) :); (Plot.app q21 (Plot.app (ly q17) q19) :)
                                                                have q23 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x =>
                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i => e (X i) (Y i)) q22
                                                                have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q13) (fun i => e (X i) (Y i)) q23
                                                                have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                have q26 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q14 q15 _ (@instSupportSupp I q13)
                                                                have q27 := @Scale.instIsStrictOrderedRingR G
                                                                exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q16 (Sums.mul_left _ 1000000 q24) True.intro q0))) <;> intro i <;>
    unfold e <;> (first
                  | (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (t ≤ x ∧ ¬s ≤ y) (@instDecidableAnd (t ≤ x) (¬s ≤ y) (Classical.propDecidable (t ≤ x)) (@instDecidableNot (s ≤ y) (Classical.propDecidable (s ≤ y)))) 1 0) (1000000 * (x - y) ^ 2) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                        have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                        have q3 := Stage.Mark.leak (Stage.Eval.cut q1 t) (Stage.Eval.cut q2 s)
                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                        have q5 := Stage.Val.mul_l (Stage.Eval.d q1 q2) (@Stage.scalar_default G 1000000)
                        have q6 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (if t ≤ x ∧ ¬s ≤ y then 1 else 0) (@HMul.hMul (NSA.Obj.El (fixed ℝ))
                          (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1000000) ((x - y) ^ 2)) :) q0
                        exact Stage.finish _ (Stage.le q3 q5) q6))
                  | (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (-s ≤ y ∧ ¬-t ≤ x) (@instDecidableAnd (-s ≤ y) (¬-t ≤ x) (Classical.propDecidable (-s ≤ y)) (@instDecidableNot (-t ≤ x) (Classical.propDecidable (-t ≤ x)))) 1 0) (1000000 * (x - y) ^ 2) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        have q1 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                        have q2 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                        have q3 := Stage.Mark.leak (Stage.Eval.cut q1 (-s)) (Stage.Eval.cut q2 (-t))
                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                        have q5 := Stage.Val.mul_l (Stage.Eval.d q2 q1) (@Stage.scalar_default G 1000000)
                        have q6 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (if -s ≤ y ∧ ¬-t ≤ x then 1 else 0) (@HMul.hMul (NSA.Obj.El (fixed ℝ))
                          (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1000000) ((x - y) ^ 2)) :) q0
                        exact Stage.finish _ (Stage.le q3 q5) q6))) <;> intros <;> split_ifs <;> (first
                                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                                     rename_i qi1 qi2 _ _ qi3
                                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                                                                     have q21 := fun (q1 : (¬1 ≤ 1000000 * (qi1 - qi2) ^ 2 :)) =>
                                                                                                       have q4 : ((1000000 * (qi1 - qi2) ^ 2 :) : (NSA.Obj.El (fixed ℝ))) < 1 := ((not_le.mp q1) :);
                                                                                                       have q5 : ((s + 1 / 1000) : (NSA.Obj.El (fixed ℝ))) ≤ t := (h :); have q6 : (t : (NSA.Obj.El (fixed ℝ))) ≤ qi1 := ((And.left qi3) :);
                                                                                                       have q7 : ((s + 1 / 1000) : (NSA.Obj.El (fixed ℝ))) ≤ t := (h :); have q8 : ((s + 1 / 1000) : (NSA.Obj.El (fixed ℝ))) ≤ t := (h :);
                                                                                                       have q9 : (qi2 : (NSA.Obj.El (fixed ℝ))) < s := ((not_le.mp (And.right qi3)) :);
                                                                                                       have q10 : (qi2 : (NSA.Obj.El (fixed ℝ))) < s := ((not_le.mp (And.right qi3)) :);
                                                                                                       have q11 : (t : (NSA.Obj.El (fixed ℝ))) ≤ qi1 := ((And.left qi3) :); have q12 : (qi2 : (NSA.Obj.El (fixed ℝ))) < s := ((not_le.mp
                                                                                                       (And.right qi3)) :); have q13 : (qi2 : (NSA.Obj.El (fixed ℝ))) < s := ((not_le.mp (And.right qi3)) :);
                                                                                                       have q14 : (qi2 : (NSA.Obj.El (fixed ℝ))) < s := ((not_le.mp (And.right qi3)) :);
                                                                                                       have q15 : (t : (NSA.Obj.El (fixed ℝ))) ≤ qi1 := ((And.left qi3) :); have q16 : ((s + 1 / 1000) : (NSA.Obj.El (fixed ℝ))) ≤ t := (h :);
                                                                                                       have q17 : (qi2 : (NSA.Obj.El (fixed ℝ))) < s := ((not_le.mp (And.right qi3)) :);
                                                                                                       have q18 : (t : (NSA.Obj.El (fixed ℝ))) ≤ qi1 := ((And.left qi3) :); have q19 : (t : (NSA.Obj.El (fixed ℝ))) ≤ qi1 := ((And.left qi3) :);
                                                                                                       (lt_irrefl _ (by linear_combination (mul_self_nonneg (1 + -1000 * t + 1000 * s)) + q4 + 1000000 * (mul_nonneg (sub_nonneg.mpr q5)
                                                                                                                          (sub_nonneg.mpr q6)) + 2000 * q7 + 2000000 * (mul_nonneg (sub_nonneg.mpr q8) (le_of_lt
                                                                                                                          (sub_pos.mpr q9))) + 2000 * q10 + 1000000 * (mul_nonneg (sub_nonneg.mpr q11) (le_of_lt
                                                                                                                          (sub_pos.mpr q12))) + 1000000 * (mul_pos (sub_pos.mpr q13) (sub_pos.mpr q14)) + 1000000 * (mul_nonneg
                                                                                                                          (sub_nonneg.mpr q15) (le_of_lt (add_pos_of_pos_of_nonneg (add_pos (add_pos_of_pos_of_nonneg (mul_pos
                                                                                                                          (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < (1 / 1000)) (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 1))
                                                                                                                          (sub_nonneg.mpr q16)) (sub_pos.mpr q17)) (sub_nonneg.mpr q18)))) + 1000 * q19 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                     exact Classical.byContradiction q21)
                                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                                     rename_i qi1 qi2 _ _ _
                                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                                     have q5 := fun (q1 : (¬0 ≤ 1000000 * (qi1 - qi2) ^ 2 :)) =>
                                                                                                       have q3 : ((1000000 * (qi1 - qi2) ^ 2 :) : (NSA.Obj.El (fixed ℝ))) < 0 := ((not_le.mp q1) :);
                                                                                                       (lt_irrefl _ (by linear_combination (mul_self_nonneg (qi2 + -1 * qi1)) + (1 / 1000000) * q3 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                     exact Classical.byContradiction q5)
                                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                                     rename_i qi1 qi2 _ _ qi3
                                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 999998)
                                                                                                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
                                                                                                     have q21 := fun (q1 : (¬1 ≤ 1000000 * (qi1 - qi2) ^ 2 :)) => have q3 : (qi1 : (NSA.Obj.El (fixed ℝ))) < (-t) := ((not_le.mp
                                                                                                       (And.right qi3)) :); have q5 : ((s + 1 / 1000) : (NSA.Obj.El (fixed ℝ))) ≤ t := (h :);
                                                                                                       have q6 : ((-s) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.left qi3) :); have q7 : (qi1 : (NSA.Obj.El (fixed ℝ))) < (-t) := ((not_le.mp
                                                                                                       (And.right qi3)) :); have q8 : ((1000000 * (qi1 - qi2) ^ 2 :) : (NSA.Obj.El (fixed ℝ))) < 1 := ((not_le.mp q1) :);
                                                                                                       have q9 : ((s + 1 / 1000) : (NSA.Obj.El (fixed ℝ))) ≤ t := (h :); have q10 : ((-s) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.left qi3) :);
                                                                                                       have q11 : ((s + 1 / 1000) : (NSA.Obj.El (fixed ℝ))) ≤ t := (h :); have q12 : ((s + 1 / 1000) : (NSA.Obj.El (fixed ℝ))) ≤ t := (h :);
                                                                                                       have q13 : ((-s) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.left qi3) :); have q14 : (qi1 : (NSA.Obj.El (fixed ℝ))) < (-t) := ((not_le.mp
                                                                                                       (And.right qi3)) :); have q15 : ((-s) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.left qi3) :);
                                                                                                       have q16 : ((-s) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.left qi3) :);
                                                                                                       have q17 : ((s + 1 / 1000) : (NSA.Obj.El (fixed ℝ))) ≤ t := (h :); have q18 : (qi1 : (NSA.Obj.El (fixed ℝ))) < (-t) := ((not_le.mp
                                                                                                       (And.right qi3)) :); have q19 : (qi1 : (NSA.Obj.El (fixed ℝ))) < (-t) := ((not_le.mp (And.right qi3)) :);
                                                                                                       (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr q3) (add_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos
                                                                                                                          (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < (1 / 1000)) (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 1))
                                                                                                                          (sub_nonneg.mpr q5)) (sub_nonneg.mpr q6)) (sub_pos.mpr q7))) + (1 / 1000000) * q8 + (mul_nonneg (sub_nonneg.mpr q9)
                                                                                                                          (sub_nonneg.mpr q10)) + (1 / 500) * q11 + (mul_nonneg (le_of_lt (add_pos (add_pos_of_pos_of_nonneg
                                                                                                                          (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < (1 / 1000))
                                                                                                                          (by norm_num : (0 : (NSA.Obj.El (fixed ℝ))) < 1)) (sub_nonneg.mpr q12)) (sub_nonneg.mpr q13)) (sub_pos.mpr q14)))
                                                                                                                          (sub_nonneg.mpr q15)) + (1 / 1000) * q16 + (1 / 1000000) * (mul_self_nonneg (1 + 1000 * s + -1000 * t)) + (mul_nonneg
                                                                                                                          (sub_nonneg.mpr q17) (le_of_lt (sub_pos.mpr q18))) + (1 / 1000) * q19 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                                                     exact Classical.byContradiction q21))

theorem mark_join (h : 2*s ≤ t) :
    mark (lx := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›)) m (fun i =>
      X i + Y i) t ≤ mark m X s lx ⊔ mark m Y s ly := by
  have a : ∀ i, (X i + Y i).cut t ≤ (X i).cut s ⊔ (Y i).cut s := by
    intro i; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → t ≤ x + y → s ≤ x ∨ s ≤ y from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                 have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                 have q3 := Stage.Mark.sup (Stage.Eval.cut q1 s) (Stage.Eval.cut q2 s)
                 have q4 := Stage.Mark.le_iff (Stage.Eval.cut (Stage.Eval.add q1 q2) t) q3
                 exact Stage.finish _ (Stage.Two.goal q4) q0)); intros; grind
  have b : ∀ i, (X i).cut (-s) ⊓ (Y i).cut (-s) ≤ (X i + Y i).cut (-t) := by
    intro i; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -s ≤ x ∧ -s ≤ y → -t ≤ x + y from (by
                 set_option backward.isDefEq.respectTransparency false in
                 have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                 have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                 have q3 := Stage.Mark.inf (Stage.Eval.cut q1 (-s)) (Stage.Eval.cut q2 (-s))
                 have q4 := Stage.Mark.le_iff q3 (Stage.Eval.cut (Stage.Eval.add q1 q2) (-t))
                 exact Stage.finish _ (Stage.Two.goal q4) q0)); intros; (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1 qi2 _ _ qi3
                                                                         have q6 := fun (q1 : ¬-t ≤ qi1 + qi2) => have q2 : ((-s) : (NSA.Obj.El (fixed ℝ))) ≤ qi1 := ((And.left qi3) :);
                                                                           have q3 : ((qi1 + qi2) : (NSA.Obj.El (fixed ℝ))) < (-t) := ((not_le.mp q1) :); have q4 : ((-s) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.right qi3) :);
                                                                           (lt_irrefl _ (by linear_combination h + q2 + q3 + q4 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                                         exact Classical.byContradiction q6)
  constructor
  · exact emit_mono a
  · exact emit_mono b

theorem mark_absorb (h : s + strip ≤ t) (n : strip ≤ t)
    (k : mark m X strip lx ≤ mark m Y (-strip) ly) :
    mark m X t lx ≤ mark (lx := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›)) m (fun i => X i + Y i) s := by
  obtain ⟨a,b⟩ := mark_le.mp k
  rw [mark_le]
  refine ⟨leak_low (la := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (legal_auto t J))
    (lb := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Flag.legal_add J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app
                (ly J) ‹Plot x›))) (legal_auto s J)) a ?_,leak_low (la := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Flag.legal_add J)
                                                                               (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›))) (legal_auto (-s) J))
    (lb := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (legal_auto (-t) J)) b ?_⟩
  all_goals (first
             | (suffices q0 : ∀ (i : NSA.Obj.El I), Sub.leak ((X i).cut t) ((X i + Y i).cut s) ≤ Sub.leak ((X i).cut strip) ((Y i).cut (-strip)) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2
                   have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Sub.legal_leak G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app
                     (@Flag.legal_cut G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) t q1 :); have q7 := (Plot.app q4 (Plot.app (Plot.app q5 (Plot.app
                     (lx q1) q3)) q6) :); have q8 := (Plot.app (@Flag.legal_add G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q9 := (Plot.app (Plot.app q8 (Plot.app (lx q1) q3)) (Plot.app (ly q1) q3) :);
                     have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) s q1 :); (Plot.app q7 (Plot.app (Plot.app q5 q9) q10) :)
                   have q12 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
                     ((X i).cut t) ((X i + Y i).cut s)) q11
                   have q13 := @instHFiniteOfTestable _ qi1
                   let q14 := HDist.measure (HDist.unif I)
                   have q15 := @HMeasure.slim_of_testable _ q14 qi1
                   have q16 := @instModMassMeasure I G (HDist.unif I)
                   have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q14) (fun i => Sub.leak ((X i).cut t) ((X i + Y i).cut s)) q12
                   have q27 := fun (q18 : Probe) (q19 : NSA.Obj.El q18.obj → NSA.Obj.El I) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q18 :); have q22 := (Plot.app (Plot.app
                     (@Flag.legal_cut G κ C q18) q21) (Plot.app (lx q18) q20) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) strip q18 :); have q24 := (Plot.app (Plot.app (@Sub.legal_leak G κ C q18) q21)
                     (Plot.app q22 q23) :); have q25 := (Plot.app (Plot.app (@Flag.legal_cut G κ C q18) q21) (Plot.app (ly q18) q20) :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (-strip) q18 :);
                     (Plot.app q24 (Plot.app q25 q26) :)
                   have q28 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
                     ((X i).cut strip) ((Y i).cut (-strip))) q27
                   have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q14) (fun i => Sub.leak ((X i).cut strip) ((Y i).cut (-strip))) q28
                   have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportSupp I q14)
                   have q31 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q17 q29 True.intro q0))
             | (suffices q0 : ∀ (i : NSA.Obj.El I), Sub.leak ((X i + Y i).cut (-s)) ((X i).cut (-t)) ≤ Sub.leak ((Y i).cut (- -strip)) ((X i).cut (-strip)) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2
                   have q11 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q4 := (Plot.app (@Sub.legal_leak G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q5 := (Plot.app
                     (@Flag.legal_cut G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app (@Flag.legal_add G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (Plot.app (Plot.app q6
                     (Plot.app (lx q1) q3)) (Plot.app (ly q1) q3) :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (-s) q1 :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (-t) q1 :);
                     (Plot.app (Plot.app q4 (Plot.app (Plot.app q5 q7) q8)) (Plot.app (Plot.app q5 (Plot.app (lx q1) q3)) q9) :)
                   have q12 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
                     ((X i + Y i).cut (-s)) ((X i).cut (-t))) q11
                   have q13 := @instHFiniteOfTestable _ qi1
                   let q14 := HDist.measure (HDist.unif I)
                   have q15 := @HMeasure.slim_of_testable _ q14 qi1
                   have q16 := @instModMassMeasure I G (HDist.unif I)
                   have q17 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q14) (fun i => Sub.leak ((X i + Y i).cut (-s)) ((X i).cut (-t))) q12
                   have q27 := fun (q18 : Probe) (q19 : NSA.Obj.El q18.obj → NSA.Obj.El I) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q18 :); have q22 := (Plot.app (Plot.app
                     (@Flag.legal_cut G κ C q18) q21) (Plot.app (ly q18) q20) :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (- -strip) q18 :); have q24 := (Plot.app (Plot.app (@Sub.legal_leak G κ C q18) q21)
                     (Plot.app q22 q23) :); have q25 := (Plot.app (Plot.app (@Flag.legal_cut G κ C q18) q21) (Plot.app (lx q18) q20) :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℝ)) (-strip) q18 :);
                     (Plot.app q24 (Plot.app q25 q26) :)
                   have q28 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Sub.leak
                     ((Y i).cut (- -strip)) ((X i).cut (-strip))) q27
                   have q29 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q14) (fun i => Sub.leak ((Y i).cut (- -strip)) ((X i).cut (-strip))) q28
                   have q30 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q15 q16 _ (@instSupportSupp I q14)
                   have q31 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q17 q29 True.intro q0))); intro i; 
                                (first
                                 | (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (t ≤ x ∧ ¬s ≤ x + y) (@instDecidableAnd (t ≤ x) (¬s ≤ x + y) (Classical.propDecidable (t ≤ x)) (@instDecidableNot (s ≤ x + y) (Classical.propDecidable (s ≤ x + y)))) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (strip ≤ x ∧ ¬-strip ≤ y) (@instDecidableAnd (strip ≤ x) (¬-strip ≤ y) (Classical.propDecidable (strip ≤ x)) (@instDecidableNot (-strip ≤ y) (Classical.propDecidable (-strip ≤ y)))) 1 0) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                                       have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                                       have q3 := Stage.Mark.leak (Stage.Eval.cut q1 t) (Stage.Eval.cut (Stage.Eval.add q1 q2) s)
                                       have q4 := Stage.Mark.leak (Stage.Eval.cut q1 strip) (Stage.Eval.cut q2 (-strip))
                                       exact Stage.finish _ (Stage.le q3 q4) q0))
                                 | (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@ite (NSA.Obj.El (fixed ℝ)) (-s ≤ x + y ∧ ¬-t ≤ x) (@instDecidableAnd (-s ≤ x + y) (¬-t ≤ x) (Classical.propDecidable (-s ≤ x + y)) (@instDecidableNot (-t ≤ x) (Classical.propDecidable (-t ≤ x)))) 1 0) (@ite (NSA.Obj.El (fixed ℝ)) (- -strip ≤ y ∧ ¬-strip ≤ x) (@instDecidableAnd (- -strip ≤ y) (¬-strip ≤ x) (Classical.propDecidable (- -strip ≤ y)) (@instDecidableNot (-strip ≤ x) (Classical.propDecidable (-strip ≤ x)))) 1 0) from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                                       have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
                                       have q3 := Stage.Mark.leak (Stage.Eval.cut (Stage.Eval.add q1 q2) (-s)) (Stage.Eval.cut q1 (-t))
                                       have q4 := Stage.Mark.leak (Stage.Eval.cut q2 (- -strip)) (Stage.Eval.cut q1 (-strip))
                                       exact Stage.finish _ (Stage.le q3 q4) q0))); intros; split_ifs <;> grind

theorem mark_light (h : s + strip ≤ t)
    (k : ∀ i, (Y i).Within (-strip) strip) (ly : Legal Y) :
    mark m X t lx ≤ mark (lx := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›)) m (fun i => X i + Y i) s ∧
    mark (lx := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_add J) (legal_auto V J)) (Plot.app (lx J) ‹Plot x›)) (Plot.app (ly J) ‹Plot x›)) m (fun i => X i + Y i) t ≤ mark m X s lx := by
  constructor <;> constructor <;> apply emit_mono <;> intro i <;>
    (first
     | (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -strip ≤ y ∧ y ≤ strip → t ≤ x → s ≤ x + y from (by
           set_option backward.isDefEq.respectTransparency false in
           have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
           have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
           have q3 := Stage.Mark.le_iff (Stage.Eval.cut q1 t) (Stage.Eval.cut (Stage.Eval.add q1 q2) s)
           have q4 := Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@Stage.Eval.within_iff G κ C V _ _ _ _ _ q2 _ _)) (k i)
           exact Stage.finish _ q4 q0))
     | (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -strip ≤ y ∧ y ≤ strip → -s ≤ x + y → -t ≤ x from (by
           set_option backward.isDefEq.respectTransparency false in
           have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
           have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
           have q3 := Stage.Mark.le_iff (Stage.Eval.cut (Stage.Eval.add q1 q2) (-s)) (Stage.Eval.cut q1 (-t))
           have q4 := Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@Stage.Eval.within_iff G κ C V _ _ _ _ _ q2 _ _)) (k i)
           exact Stage.finish _ q4 q0))
     | (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -strip ≤ y ∧ y ≤ strip → t ≤ x + y → s ≤ x from (by
           set_option backward.isDefEq.respectTransparency false in
           have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
           have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
           have q3 := Stage.Mark.le_iff (Stage.Eval.cut (Stage.Eval.add q1 q2) t) (Stage.Eval.cut q1 s)
           have q4 := Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@Stage.Eval.within_iff G κ C V _ _ _ _ _ q2 _ _)) (k i)
           exact Stage.finish _ q4 q0))
     | (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → -strip ≤ y ∧ y ≤ strip → -s ≤ x → -t ≤ x + y from (by
           set_option backward.isDefEq.respectTransparency false in
           have q1 := @Stage.Eval.x G κ C V (X i) (Y i) (stageOf (X i) (Y i))
           have q2 := @Stage.Eval.y G κ C V (X i) (Y i) (stageOf (X i) (Y i))
           have q3 := Stage.Mark.le_iff (Stage.Eval.cut q1 (-s)) (Stage.Eval.cut (Stage.Eval.add q1 q2) (-t))
           have q4 := Stage.usingHyp _ (Stage.Two.goal q3) (@Stage.Two.hyp G κ C V _ _ _ _ _ (@Stage.Eval.within_iff G κ C V _ _ _ _ _ q2 _ _)) (k i)
           exact Stage.finish _ q4 q0))) <;> intros <;> (first
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 qi2 _ _ qi3 qi4
                                                            have q5 := fun (q1 : ¬s ≤ qi1 + qi2) => have q2 : ((qi1 + qi2) : (NSA.Obj.El (fixed ℝ))) < s := ((not_le.mp q1) :);
                                                              have q3 : ((-strip) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.left qi3) :); (lt_irrefl _ (by linear_combination h + q2 + q3 + qi4 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                            exact Classical.byContradiction q5)
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 qi2 _ _ qi3 qi4
                                                            have q5 := fun (q1 : ¬-t ≤ qi1) => have q2 : (qi2 : (NSA.Obj.El (fixed ℝ))) ≤ strip := ((And.right qi3) :); have q3 : (qi1 : (NSA.Obj.El (fixed ℝ))) < (-t) := ((not_le.mp q1) :);
                                                              (lt_irrefl _ (by linear_combination q2 + q3 + h + qi4 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                            exact Classical.byContradiction q5)
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 qi2 _ _ qi3 qi4
                                                            have q5 := fun (q1 : ¬s ≤ qi1) => have q2 : (qi2 : (NSA.Obj.El (fixed ℝ))) ≤ strip := ((And.right qi3) :); have q3 : (qi1 : (NSA.Obj.El (fixed ℝ))) < s := ((not_le.mp q1) :);
                                                              (lt_irrefl _ (by linear_combination q2 + q3 + h + qi4 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                            exact Classical.byContradiction q5)
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 qi2 _ _ qi3 qi4
                                                            have q5 := fun (q1 : ¬-t ≤ qi1 + qi2) => have q2 : ((qi1 + qi2) : (NSA.Obj.El (fixed ℝ))) < (-t) := ((not_le.mp q1) :);
                                                              have q3 : ((-strip) : (NSA.Obj.El (fixed ℝ))) ≤ qi2 := ((And.left qi3) :); (lt_irrefl _ (by linear_combination h + q2 + q3 + qi4 : (0 : (NSA.Obj.El (fixed ℝ))) < 0) :)
                                                            exact Classical.byContradiction q5))
