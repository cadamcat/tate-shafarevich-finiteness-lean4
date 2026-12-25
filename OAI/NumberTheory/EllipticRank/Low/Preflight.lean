-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Low.Auto

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX OAI.NumberTheory.RankCircuits.Square
set_option synthInstance.maxSize 4096

section
variable {G L : Scale} {kx : Sig G} {ky : Sig L} {C : HX G kx} {D : HX L ky}
variable {X : C.Obj} {x : D.Obj}
variable {t : Tune G L}

theorem sends_on (a : Portal t X x) {P : RadialView X} {p : RadialView x} {l r}
    (h : ∀ b, a.Maps a (P b) (p b)) (k : Legal p) :
    Sends t (P.On l r) (p.On l r) :=
  fun e => ⟨k,
    fun i j => ((h i).comp (h j)).eq (h _) (e.comp i j),
    (h l).eq (a.zero a) e.left, (h r).eq a.id e.right⟩

open Classical in
theorem span_cond (A : Prop) [Decidable A]
    {u v : G.R} {c d : L.R} (h : t.Span u c) (k : t.Span v d) :
    t.Span (if A then u else v) (if A then c else d) := by
  split <;> assumption

end

/-- Clauses to transfer separately, not by portal inference. -/
structure Crew (z : Plates true) : Prop where
  fly_mask_le {s p m} :
    z.Live s → z.Has p → z.Valid m → ∀ U f, (z.fly s p m m (z.mask f)).image U ≤ U
  Y_off {s} : ¬ z.Live s → ∀ p m, z.Y s p m = z.Vy s.mu p
  ht_v (x : ℝˢ) : z.height (z.v x) = 0
  vx_desc {x y A} : z.Pass x y A →
    ∃ h : Descends (z.V x) (z.V y) (z.track A), z.vx x y A = h.hom
  vy₂_desc {p x y A} : z.Has p → z.Pass x y A →
    ∃ h : Descends (z.V₂ x p) (z.V₂ y p) (z.track A), z.vy₂ p x y A = h.hom

namespace Render

variable {z : Plates false} {ρ : Scope z.toParams} {o : KitParts ρ.drop}
variable (F : Render z ρ o)
include F


set_option maxHeartbeats 4000000 in
theorem flies {s p m n A} :
    z.Flies s p m n A ↔ o.out.Flies s p m n A := by
  let pred (P : z.Passports) : Prop := Transfer.Prog.readProp ((ρ : (_ : (_ : (_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb
    (delta% (delta% ρ.1).2).K p → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K) → Prop)) × Stamp) × Nat.Primes) × Gauge) × Gauge) × (FinEmb
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2) → Gal((delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).K/ℚ) → Matrix
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).K)) (fun ρ =>
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)
    (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb (delta% (delta% ρ.1).2).K p → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix
    (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K) → Prop)) × Stamp) × Nat.Primes) × Gauge) × Gauge) (fun ρ => FinEmb (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).K
    (delta% (delta% (delta% ρ.1).1).2) → Gal((delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).K/ℚ) → Matrix (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2).K) (Params.localMat z.toParams p) (Transfer.Prog.push
    ((_ : (_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb (delta% (delta% ρ.1).2).K p → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2)
    (delta% (delta% ρ.1).2).K) → Prop)) × Stamp) × Nat.Primes) × Gauge) (fun ρ => Gauge) (fixed Gauge) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb
    (delta% (delta% ρ.1).2).K p → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K) → Prop)) × Stamp) × Nat.Primes) (fun ρ => Gauge) (fixed Gauge) (Transfer.Prog.push
    ((_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb (delta% (delta% ρ.1).2).K p → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2)
    (delta% (delta% ρ.1).2).K) → Prop)) × Stamp) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb
    (delta% (delta% ρ.1).2).K p → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K) → Prop)) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type)
    (fun ρ => Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb (delta% (delta% ρ.1).2).K p → Gal((delta% (delta% ρ.1).2).K/ℚ) → Matrix (delta% ρ.2) (delta% ρ.2) (delta% (delta% ρ.1).2).K) → Prop) (Params.Passports z.toParams)
    (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1))
    (delta% z.toSettings.12)) P) s) p) m) n) A)
  change pred z.permit ↔ pred o.out.permit
  rw [F.permit]

theorem sends_flies {s p m n A} :
    Sends F.tune (z.Flies s p m n A) (o.out.Flies s p m n A) := F.flies.mp

set_option linter.unusedSectionVars false

theorem pass {x y A} (h : o.out.Pass x y A) : z.Pass x y A :=
  ⟨h.left,h.right,h.ok,h.covers⟩

theorem mod {x} (h : o.out.G.Mod x) : z.G.Mod x := by
  change ρ.L.Mod x at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := q2.G
   have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := q2.bar
   let q8 := Tropic.Step.one q6
   have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q10 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q7 q8 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q11 := Tropic.Step.cost q6 (Scale.v ρ.L)
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q8) fun h => Scale.v ρ.L)) (Tropic.fork q6 3 (fun h => x) (Tropic.fork q6 4 (fun h => 2) fun h =>
     Tropic.Op.sub q6 2 (Scale.v ρ.L))) }) 1 q8 11 rfl rfl
   have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
   have q16 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 _ _ (@Tropic.Lin.rscale q6 _ _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) q8 _ q13 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 _ _ _
     (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q17 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q8) fun h => Scale.v ρ.L)) (Tropic.fork q6 3 (fun h => x) (Tropic.fork q6 4 (fun h => 2) fun h =>
     Tropic.Op.sub q6 2 (Scale.v ρ.L))) }) 2 (Scale.v ρ.L) 11 rfl rfl
   have q18 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q8) fun h => Scale.v ρ.L)) (Tropic.fork q6 3 (fun h => x) (Tropic.fork q6 4 (fun h => 2) fun h =>
     Tropic.Op.sub q6 2 (Scale.v ρ.L))) }) 5 (Tropic.Op.sub q6 2 (Scale.v ρ.L)) 11 rfl rfl
   have q19 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v ρ.L))) (Tropic.Op.leSub q6 2 (Scale.v ρ.L)) (Scale.two_le ρ.L)
   have q22 := fun (q15 : ¬Tropic.Promo q6 true q8 (Scale.v ρ.L)) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q15) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q18 q19) :); (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q8) fun h => Scale.v ρ.L)) (Tropic.fork q6 3
                                                                        (fun h => x) (Tropic.fork q6 4 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v ρ.L))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q13 (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q20) 1
                                                                        (@Tropic.checked q6 _ _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q23 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22)
   let q24 := Tropic.Step.two q6
   have q25 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 _ 11 rfl rfl) _ _ q13 (@Scope.le z.toParams ρ) (Tropic.Step.cmp_link _ q24 _ _ q23 q10) (@Tropic.Mag.rootMark q6 _)
   have q29 := fun (q27 : Tropic.Good q6 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q27)
   have q30 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q8) fun h => Scale.v ρ.L)) (Tropic.fork q6 3 (fun h => x) (Tropic.fork q6 4 (fun h => 2) fun h =>
     Tropic.Op.sub q6 2 (Scale.v ρ.L))) }) 0 q11 11 rfl rfl
   have q32 := Tropic.Mag.ofUnit q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q8) fun h => Scale.v ρ.L)) (Tropic.fork q6 3 (fun h => x) (Tropic.fork q6 4 (fun h => 2) fun h =>
     Tropic.Op.sub q6 2 (Scale.v ρ.L))) }) (Scale.v q3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q14
   have q40 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q8) fun h => Scale.v ρ.L)) (Tropic.fork q6 3 (fun h => x) (Tropic.fork q6 4 (fun h => 2) fun h =>
     Tropic.Op.sub q6 2 (Scale.v ρ.L))) }) 3 x 11 rfl rfl
   have q42 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q8) fun h => Scale.v ρ.L)) (Tropic.fork q6 3 (fun h => x) (Tropic.fork q6 4 (fun h => 2) fun h =>
     Tropic.Op.sub q6 2 (Scale.v ρ.L))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
   have q44 := fun (q1 : ¬Scale.Mod q3 x) => have q36 := (fun (q26 : Tropic.Cmp q6 q24 q11 q8) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ q13 q26 q29 (Tropic.Mag.twoMark q6 (Scale.v q3)) :);
     have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q11 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q31) (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 3 x 11 rfl rfl) _ _ q13 h (@Tropic.Step.cmp_z q6 _ x q8 q1) q33 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q6 _ 3 x 11 rfl rfl) q1 q10 _ q34
     (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q37 := (Tropic.Mag.weak _ _ _ q24 _ _ (@Tropic.spot_intro q6 _ 0 q11 11 rfl rfl) _ _ q17 (Tropic.Step.cost_ub _ _ q36) q29 (Tropic.Mag.twoMark q6
     (Scale.v q3)) :); have q38 := (Tropic.Mag.plus _ _ _ _ q25 _ q37 :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q38) (@Tropic.checked q6 _ _ 11 rfl rfl) :);
     have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ q13 h (Tropic.Step.cmp_z q6 (Scale.v q3) x q8 q1) q39 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q40 q1 q10 _ q41 q42 :); (Tropic.Mag.finish _ _ q43 :)
   exact Classical.byContradiction q44)

end Render
