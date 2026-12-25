-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Square.Fields
public import OAI.NumberTheory.RankCircuits.Square.Stamp
public import OAI.NumberTheory.RankCircuits.Square.Roof
public import OAI.NumberTheory.RankCircuits.Square.Kit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace NF
variable (k : NF)

def kits : Obj := @Transfer.Prog.readType ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                      (set_option backward.isDefEq.respectTransparency false in
                       exact StationField.nf hpb0.snd))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (delta% ρ.2).K) ρ)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k)
def kitCost (w : k.kits) : ℝˢ := @Transfer.Prog.read (@Sigma ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      exact StationField.nf (Sigma.snd (β := fun (ρ : PUnit.{1}) => StationField) (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (hpb0.snd (β := fun (ρ : PUnit.{1}) =>
                                        StationField))))))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ))) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).cost) (@Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => @Kit (delta% ρ.2).K _ (((fun hpb0 => (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      exact StationField.nf (Sigma.snd (β := fun (ρ : PUnit.{1}) => StationField) (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (hpb0.snd (β := fun (ρ : PUnit.{1}) =>
                                        StationField))))))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (StationField.K (delta% (Sigma.mk (β := fun (ρ : PUnit.{1}) => StationField) PUnit.unit (delta% ρ.2)).2))) ρ)) (kits k) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) w) (fixed ℝ) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Kit (q2
                                        (q4.run i)).K) (q6 : Rep q4.stage w q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                        (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (kits k) _ w _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.cost) _ (fixed ℝ) _ q8
                                        (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (kits k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                        (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q12 :)
                                      exact Transfer.doneClose _ _ q14))

/-- Real degree parameter. -/
def dg : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × StationField) (fun ρ => ℝ) (fun ρ => Nat.cast (Module.finrank ℚ (delta% ρ.2).K)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k)
  (fixed ℝ) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Module.finrank ℚ ρ.2.K)) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q6 :)
                    exact Transfer.doneClose _ _ q8))
def rd : ℝˢ := @Transfer.Prog.read ((_ : PUnit.{1}) × StationField) (fun ρ => ℝ) (fun (ρ : (_ : PUnit.{1}) × StationField) => @rdLog (delta% ρ.2).K _ (((fun hpb0 => (by
                   (set_option backward.isDefEq.respectTransparency false in
                    exact StationField.nf hpb0.snd))) : ∀ (ρ : (_ : PUnit.{1}) × StationField), NumberField (delta% ρ.2).K) ρ)) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) (fixed ℝ) (by
                   (set_option backward.isDefEq.respectTransparency false in
                    have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => rdLog ρ.2.K) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q6 :)
                    exact Transfer.doneClose _ _ q8))
def Ram (p : HPrime) : Prop := @Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × Nat.Primes) × StationField) (fun (ρ : (_ : (_ : PUnit.{1}) × Nat.Primes) × StationField) => @Dvd.dvd ℤ _ (Nat.cast (delta% (delta% ρ.1).2).val)
  (@NumberField.discr (delta% ρ.2).K _ (((fun hpb0 => (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    exact StationField.nf hpb0.snd))) : ∀ (ρ : (_ : (_ : PUnit.{1}) × Nat.Primes) × StationField), NumberField (delta% ρ.2).K) ρ))) (Transfer.Prog.push ((_ : PUnit.{1}) × Nat.Primes) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Nat.Primes) hPrimes Transfer.Prog.empty p) k)

theorem dg_ge : 1 ≤ k.dg := by
  (suffices q0 : ∀ (x2 : StationField), @LE.le ℝ _ 1 (@Nat.cast ℝ _ (@Module.finrank ℚ x2.K _ _ (@Algebra.toModule ℚ x2.K Rat.commSemiring Field.toSemifield.toDivisionSemiring.toSemiring (@DivisionRing.toRatAlgebra x2.K _ (dg._proof_2
     ⟨PUnit.unit, x2⟩))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q5 k q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q6
        (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Module.finrank ℚ ρ.2.K)) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q9 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type 1) StationField) q10 :)
      have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 1) :); have q19 := (fun
        (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (dg k) _ (fun i => Nat.cast (Module.finrank ℚ (q2 i).K)) q4 q14 :);
        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q19 :)
      exact Transfer.doneClose _ _ q21); clear k dg_ge; intro k); exact_mod_cast Module.finrank_pos

theorem rd_nonneg : 0 ≤ k.rd := by
  (suffices q0 : ∀ (x2 : StationField), @LE.le ℝ _ 0 (@rdLog x2.K _ (kits._proof_1 ⟨PUnit.unit, x2⟩)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q12 := fun (q5 : ShelfModel.Stage) => have q10 := (fun (q6 : ShelfModel.Sample → StationField) (q7 : Rep q5 k q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q6
        (@Transfer.Prog.models_empty q5) q7 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => rdLog ρ.2.K) _ (fixed ℝ) _ q8 (@Transfer.tr_std q5 Type ℝ) :); (Transfer.doneBase q5 _ q9 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 (Type 1) StationField) q10 :)
      have q21 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q19 := (fun
        (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q12) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (rd k) _ (fun i => rdLog (q2 i).K) q4 q14 :);
        have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q2 q17)) :); (Transfer.doneBase q1 _ q18 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q19 :)
      exact Transfer.doneClose _ _ q21); clear k rd_nonneg; intro k); exact rdLog_nonneg _

theorem cost_nonneg (w : k.kits) : 0 ≤ k.kitCost w := by
  (suffices q0 : ∀ (x3 : StationField), ∀ (x4 : @Kit x3.K _ (kits._proof_1 ⟨PUnit.unit, x3⟩)), 0 ≤ x4.cost from (by
      set_option backward.isDefEq.respectTransparency false in
      have q21 := fun (q8 : ShelfModel.Stage) => have q19 := (fun (q9 : ShelfModel.Sample → StationField) (q10 : Rep q8 k q9) => have q17 := (fun (q11 : Reidx q8) (q12 : (i : ShelfModel.Sample) → Kit (q9 (q11.run i)).K)
        (q13 : Rep q11.stage w q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ k _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Kit ρ.2.K) (kits k) _ w _ q12 q14 q13 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.cost) _ (fixed ℝ) _ q15 (@Transfer.tr_std q11.stage Type ℝ) :);
        (Transfer.doneBase q11.stage _ q16 :) :); (Transfer.discharge _ _ (kits k) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ k _ q9 (@Transfer.Prog.models_empty q8) q10)) q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 1) StationField) q19 :)
      have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 k q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Kit (q2 (q4.run i)).K)
        (q6 : Rep q4.stage w q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ 0) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q21) _ (@Transfer.Prog.models_push _ _ _ _ _ w _ q5 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ k _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ k q2 q3 q4)) q6) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (kitCost k w) _ (fun i => (q5 i).cost) q7 q22 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :); have q26 := (fun
        (q25 : ShelfModel.Sample) => q0 (q2 (q4.run q25)) (q5 q25) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q24 q26) :) :); (Transfer.discharge _ _ (kits k) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ k _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q30 :)
      exact Transfer.doneClose _ _ q32); clear k cost_nonneg w; intro k w); exact w.nonneg
end NF

/-- Shared data across trials. -/
structure Ambient where
  k : NF
  kit : k.kits
  complex : (Transfer.Prog.readProp ((_ : PUnit.{1}) × StationField) (fun ρ => NumberField.IsTotallyComplex (delta% ρ.2).K) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k))
  K0 : ℝˢ
  bound_K0 : 1 ≤ K0 ∧ K0 ≼ 1


/--
* Scale `G` for HX; `sharp` alignment scale at least as fine.
* `h`, `r` intermediate scales, `r < h < G`.
* Bar length `bar` (`r`-moderate).
* Scale `u` for user parameters, prime count and log-primes.
* Digit normalization `n`; persistence `T`.
* Lane index type `L`, internally finite nonempty with no size constraint.
* Menu of retained primes.
* `roomy` controls width range (see `Rectangle.Guards`).
-/
structure Settings where
  G : Scale
  sharp : Scale
  sharp_ge : G ≤ sharp
  h : Scale
  r : Scale
  bar : ℝˢ
  u : Scale
  gaps : ⊥ < u ∧ (1 ≺ₐ[u.v] bar) ∧ 0 < bar ∧ r.Mod bar ∧ r < h ∧ h < G
  n : ℕˢ
  T : ℕˢ
  bounds : (1 ≺ₐ[sharp.v] (T : ℝˢ)) ∧ ((T : ℝˢ)^4 ≺ₐ[sharp.v] (n : ℝˢ))
  L : Obj.{0}
  [finite : HFinite L]
  [nonempty : Nonempty L]
  primes : HFinset hPrimes
  [small : u.Light primes]
  log_mod (p : HPrime) : p ∈ primes → u.Mod p.log
  q : HPrime
  q_mem : q ∈ primes
  roomy : Bool := false

namespace Settings

attribute [instance] finite nonempty small

variable (z : Settings)

instance r_small : z.r.Light z.primes :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q7 := fun (q2 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q2)
       let q8 := Tropic.Step.one q4
       have q9 := Tropic.Step.cmp_link q4 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 2 q8 (And.right (Scale.v_of _ Scale.instBot._proof_1)) q7
       have q10 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => hnatCast (HFinset.card z.primes)) fun h => z.bar) }) 0 q8 5 rfl rfl
       have q11 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => hnatCast (HFinset.card z.primes)) fun h => z.bar) }) 1 (hnatCast (HFinset.card z.primes)) 5 rfl rfl
       have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v z.r) (Scale.v z.u))
       have q15 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => hnatCast (HFinset.card z.primes)) fun h => z.bar) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
       have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) z.bar q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps z)))
       have q18 := And.right (@And.right _ _ (@And.right _ _ (@gaps z)))
       have q19 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q10 (And.left q18) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.leftMark q4 _ _ _ q13)
       have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) q17 q9 _ q19 (@Tropic.checked q4 _ _ 5 rfl rfl)
       have q22 := fun (q1 : ¬Scale.Mod z.r (hnatCast (HFinset.card z.primes))) => have q12 := (Tropic.Step.cmp_z q4 (Scale.v z.r) (hnatCast (HFinset.card z.primes)) q8 q1 :); have q14 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q10
         (@Scale.light_mod _ _ _ (small z)) q12 (Tropic.Mag.rightMark _ _ _ _ q13) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q11 q1 q9 _ q14 q15 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q20) :)
       exact Classical.byContradiction q22)⟩

instance g_small : z.G.Light z.primes :=
  ⟨by (set_option backward.isDefEq.respectTransparency false in
       let q2 : (Hy ℝ) := hnatCast (HFinset.card z.primes)
       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
       have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q8 := fun (q3 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q3)
       let q9 := Tropic.Step.one q5
       have q10 := Tropic.Step.cmp_link q5 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 2 q9 (And.right (Scale.v_of _ Scale.instBot._proof_1)) q8
       let q11 := Scale.v z.G
       let q12 := Scale.v z.h
       let q13 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q11 (Scale.v z.u)) (Scale.v z.r)) q12
       have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q13)
       have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
       let q16 := Tropic.Step.cost q5 q12
       let q17 := Tropic.Step.cost q5 q11
       let q18 : (Tropic.Basis q5) := { base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q2) fun h => z.bar)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q12) fun h => q16) (Tropic.fork q5 5
         (fun h => q11) fun h => q17)) }
       have q20 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
       have q22 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.u) z.bar q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps z)))
       have q23 := And.right (@And.right _ _ (@And.right _ _ (@gaps z)))
       have q24 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 z.bar 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q9 7 rfl rfl) (And.left q23) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rightMark q5 q13 _ _ q14)
       have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 z.bar 7 rfl rfl) q22 q10 _ q24 (@Tropic.checked q5 q18 _ 7 rfl rfl)
       have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 0 q9 7 rfl rfl)
       have q27 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q18 4 q16 7 rfl rfl) (@Tropic.Mag.rightMark q5 q13 _ q12 (Tropic.Mag.rootMark q5 q13))
       have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.r) q12 q9) (@Iff.refl _) (And.left (@And.right _ _ q23))
       let q29 := Tropic.Step.two q5
       have q30 := Tropic.Mag.weak q5 q18 q13 q29 q12 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q5 q18 3 q12 7 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q5 q18 4 q16 7 rfl rfl) (Tropic.Step.cost_lb q5 q12)
         (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q5 q13)
       have q31 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q26) _ (Tropic.Mag.plus _ _ _ _ q27 _ q30)
       have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q12 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q23))) q10 _ q31
         (@Tropic.checked q5 q18 _ 7 rfl rfl)
       have q34 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
       have q35 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q18 6 q17 7 rfl rfl) q34
       have q36 := @Iff.mp _ (¬Tropic.Cmp q5 q12 q11 q9) (@Iff.refl _) (And.right (@And.right _ _ q23))
       have q37 := Tropic.Mag.weak q5 q18 q13 q29 q11 (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.spot_intro q5 q18 5 q11 7 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.spot_intro q5 q18 6 q17 7 rfl rfl) (Tropic.Step.cost_lb q5 q11)
         (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q5 q13)
       have q38 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q26) _ (Tropic.Mag.plus _ _ _ _ q35 _ q37)
       have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 5 q11 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q23))) q10 _ q38
         (@Tropic.checked q5 q18 _ 7 rfl rfl)
       have q41 := fun (q1 : ¬Scale.Mod z.G q2) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q9 7 rfl rfl) (@Scale.light_mod _ _ _ (small z))
         (Tropic.Step.cmp_z q5 q11 q2 q9 q1) q15 :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q2 7 rfl rfl) q1 q10 _ q19 q20 :);
         have q33 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q21 q25) q32 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q39) :)
       exact Classical.byContradiction q41)⟩

abbrev roof : Roof z.G :=
  ⟨z.h, z.r, by (set_option backward.isDefEq.respectTransparency false in
                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                 let q4 := Scale.v z.u
                 let q5 := Tropic.Step.one q3
                 have q6 := @Iff.mp _ (¬Tropic.Cmp q3 q4 z.bar q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps z)))
                 have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 have q10 := fun (q7 : Tropic.Good q3 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q3 2) (Tropic.Step.of_zero _ _ true q7)
                 have q11 := Tropic.Step.cmp_link q3 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 2 q5 (And.right (Scale.v_of _ Scale.instBot._proof_1)) q10
                 have q12 := And.right (@And.right _ _ (@And.right _ _ (@gaps z)))
                 let q13 := Scale.v z.r
                 let q14 := Tropic.Step.cost q3 q13
                 let q15 := Tropic.Op.sub q3 2 q13
                 let q16 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q14) fun h => q5) (Tropic.fork q3 2 (fun h => q13) fun h => z.bar)) (Tropic.fork q3 5 (Tropic.fork q3 4
                   (fun h => q4) fun h => Tropic.Step.cost q3 q4) (Tropic.fork q3 6 (fun h => 2) fun h => q15)) }
                 have q17 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q16 1 q5 11 rfl rfl)
                 let q18 := Tropic.Mag.join q3 q4 (Scale.v ⊥)
                 have q19 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q17)
                 have q24 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q3 q16 _ (@Tropic.Lin.rscale q3 q16 _ _ (@Tropic.spot_intro q3 q16 6 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q3 q16 1 q5 11 rfl rfl) 1 2
                   (Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 q16 q15 _ (@Tropic.spot_intro q3 q16 7 q15 11 rfl rfl) q13 _ (Tropic.spot_intro q3 q16 2 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q16 6 _ 11 rfl rfl)
                   (@Tropic.Op.subRow q3 _ q13)))
                 have q26 := @Iff.mp _ (Tropic.Good q3 true true q15) (Tropic.Op.leSub q3 2 q13) (Scale.two_le z.r)
                 have q27 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q16 7 q15 11 rfl rfl) q26
                 have q30 := fun (q23 : ¬Tropic.Promo q3 true q5 q13) => have q25 := (Tropic.Lin.ofNotPromo q3 q16 q5 true q13 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q16 2 q13 11 rfl rfl) q23 :);
                   have q28 := (Tropic.Lin.plus q3 q16 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q27 :);
                   (Tropic.Lin.finish q3 q16 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q3 q16 1 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                      (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q28) 1
                      (@Tropic.checked q3 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                 have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                 let q32 := Tropic.Step.two q3
                 have q33 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q3 q18)
                 have q36 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q17)
                 have q39 := fun (q37 : Tropic.Good q3 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
                 have q44 := fun (q35 : Tropic.Cmp q3 q32 q14 q5) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q16 0 q14 11 rfl rfl) _ _ (Tropic.spot_intro q3 q16 1 q5 11 rfl rfl) q35 q39 (Tropic.Mag.twoMark q3 q4) :);
                   have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q3 q16 0 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40) (@Tropic.checked q3 q16 _ 11 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                   (Tropic.spot_intro q3 q16 3 z.bar 11 rfl rfl) _ _ (Tropic.spot_intro q3 q16 1 q5 11 rfl rfl) (And.left q12) (Tropic.Step.cmp_z _ _ _ _ q6) q41 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q3 q16 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q16 3 z.bar 11 rfl rfl) q6 q11 _ q42 (@Tropic.checked q3 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :)
                 have q45 := Tropic.Mag.weak q3 q16 q18 q32 q14 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q3 q16 0 q14 11 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q16 2 q13 11 rfl rfl)
                   (Tropic.Step.cost_ub _ _ q44) q39 (Tropic.Mag.twoMark q3 q18)
                 have q50 := Tropic.spot_intro q3 q16 5 (Tropic.Step.cost q3 q4) 11 rfl rfl
                 have q51 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q3 q18)
                 have q52 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v ⊥) q4 q5) (@Iff.refl _) (@And.left _ _ (@gaps z))
                 have q53 := Tropic.Mag.weak q3 q16 q18 q32 q4 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q3 q16 4 q4 11 rfl rfl) (Tropic.Step.cost q3 q4) (Tropic.Pack.spot (Nat.pow 11 5)) q50 (Tropic.Step.cost_lb q3 q4)
                   (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q3 q18)
                 have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q50 q51) _ q53
                 have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q17) _ q54
                 have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q16 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q16 4 q4 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps z))) q11 _ q55
                   (@Tropic.checked q3 q16 _ 11 rfl rfl)
                 have q58 := fun (q1 : ¬(⊥ < z.r ∧ z.r < z.h ∧ z.h < z.G)) => have q22 := (fun (q20 : ¬Tropic.Cmp q3 (Scale.v ⊥) q13 q5) => q1 (@And.intro _ _ (@Iff.mpr _ _ (@Iff.refl _) q20) (@And.right _ _ q12)) :);
                   have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q16 2 q13 11 rfl rfl) _ _ (Tropic.spot_intro q3 q16 1 q5 11 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_link _ q32 _ _ q31 q11) q33 :);
                   have q46 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q34 _ q45) :); have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 11 rfl rfl) _ q46 (@Tropic.checked q3 q16 _ 11 rfl rfl) :);
                   have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q16 3 z.bar 11 rfl rfl) _ _ (Tropic.spot_intro q3 q16 1 q5 11 rfl rfl) (And.left q12) (Tropic.Step.cmp_z _ _ _ _ q6) q47 :);
                   have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) q6 q11 _ q48 (@Tropic.checked q3 q16 _ 11 rfl rfl) :);
                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q56) :)
                 exact Classical.byContradiction q58), z.bar, by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := And.left (@And.right _ _ (@And.right _ _ (@gaps z)))
                                                                  have q3 := And.right (@And.right _ _ (@And.right _ _ (@gaps z)))
                                                                  have q4 := fun (q1 : ¬(0 < z.bar ∧ Scale.Mod z.r z.bar)) => q1 (And.intro q2 (And.left q3))
                                                                  exact Classical.byContradiction q4), z.primes, z.primes, id⟩

abbrev Has (p : HPrime) := p ∈ z.primes


theorem on_u : 1 ≺ z.u.v ∧ 1 ≺ₐ[z.u.v] z.bar := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Scale.v z.u
   have q4 := And.right (@And.right _ _ (@And.right _ _ (@gaps z)))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 q3 z.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps z)))
   have q9 := Tropic.Step.cmp_link q6 (Scale.v z.r) z.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
   have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v ⊥) q3 q7) (@Iff.refl _) (@And.left _ _ (@gaps z))
   have q14 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q7) fun h => q3 }) 1 q3 5 rfl rfl
   have q15 := Tropic.spot_intro q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q7) fun h => q3 }) 0 q7 5 rfl rfl
   have q17 := Tropic.checked q6 ({ base := 5, env := Tropic.fork q6 0 (fun h => q7) fun h => q3 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
   have q19 := fun (q1 : ¬(Much 2 1 q3 ∧ Much q3 1 z.bar)) => have q12 := (fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q3 q7) => have q11 := (@And.intro (Much 2 1 q3) _ (@Iff.mpr _ _ (@Iff.refl _) q10) (@And.left _ _ (@And.right _ _
     (@gaps z))) :); (q1 q11 :) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q15 (Classical.byContradiction q12) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.twoMark q6 (Scale.v ⊥)) :);
     have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q14 q13 q9 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
   exact Classical.byContradiction q19)

theorem on_r :
    (z.r.v ≼ₐ[z.r.v] 1) ∧ z.r.Mod z.bar := by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := Scale.v z.r
                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                               let q6 := Tropic.Step.one q5
                                               have q7 := And.right (@And.right _ _ (@And.right _ _ (@gaps z)))
                                               have q10 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.u) z.bar q6) (@Iff.refl _) (@And.right _ _ (@on_u z))
                                               have q11 := Tropic.Step.cmp_link q5 q2 z.bar q6 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q10)
                                               have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q2) }) 0 q6 7 rfl rfl
                                               have q13 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.ofOne _ _ _ q12)
                                               have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q2) }) 2 (Tropic.Step.cost q5 q2) 7 rfl rfl
                                               have q15 := Tropic.Mag.marked _ _ _ _ _ q14 (Tropic.Mag.rootMark q5 q2)
                                               have q19 := fun (q1 : ¬(Grow q2 q2 1 ∧ Scale.Mod z.r z.bar)) => have q9 := (fun (q3 : Tropic.Cmp q5 q2 q2 q6) => q1 (@And.intro (Grow q2 q2 1) _ q3 (And.left q7)) :);
                                                 have q16 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q14 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                 (Tropic.Mag.twoMark q5 q2) :); have q17 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q15 _ q16) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 7 rfl rfl) q9 q11 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :)
                                               exact Classical.byContradiction q19)

theorem on_h :
    (1 ≺ₐ[z.h.v] z.G.v) ∧ z.r < z.h := by (set_option backward.isDefEq.respectTransparency false in
                                           have q2 := And.right (@And.right _ _ (@And.right _ _ (@gaps z)))
                                           have q3 := And.intro (And.right (And.right q2)) (And.left (And.right q2))
                                           have q4 := fun (q1 : ¬(Much (Scale.v z.h) 1 (Scale.v z.G) ∧ z.r < z.h)) => q1 q3
                                           exact Classical.byContradiction q4)

theorem on_G :
    (1 ≺ z.G.v) ∧ z.h < z.G ∧ z.G ≤ z.sharp := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q3 := And.right (@And.right _ _ (@And.right _ _ (@gaps z)))
                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                   let q6 := Tropic.Step.one q5
                                                   have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.h) (Scale.v z.G) q6) (@Iff.refl _) (And.right (And.right q3))
                                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v z.u) z.bar q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps z)))
                                                   have q9 := Tropic.Step.cmp_link q5 (Scale.v z.r) z.bar q6 (@And.right _ _ (@on_r z)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                   have q13 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => Scale.v z.G }) 1 (Scale.v z.G) 5 rfl rfl
                                                   have q14 := Tropic.spot_intro q5 ({ base := 5, env := Tropic.fork q5 0 (fun h => q6) fun h => Scale.v z.G }) 0 q6 5 rfl rfl
                                                   have q17 := fun (q1 : ¬(Much 2 1 (Scale.v z.G) ∧ z.h < z.G ∧ z.G ≤ z.sharp)) => have q12 := (fun (q10 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v z.G) q6) => q1 (@And.intro _ _
                                                     (@Iff.mpr _ _ (@Iff.refl _) q10) (@And.intro _ _ (And.right (And.right q3)) (@sharp_ge z))) :); have q15 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q14 (Classical.byContradiction q12)
                                                     (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Scale.v z.h)) :); have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 5 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ _ 1 _ 5 rfl rfl) q7 q9 _ q15 (@Tropic.checked q5 _ _ 5 rfl rfl) :); (Tropic.Mag.finish _ _ q16 :)
                                                   exact Classical.byContradiction q17)

theorem on_sharp :
    1 ≺ z.sharp.v ∧ z.G ≤ z.sharp := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q3 := Scale.v z.sharp
                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                         let q7 := Tropic.Step.two q6
                                         let q8 := Tropic.Step.cost q6 q3
                                         let q9 := Tropic.Step.one q6
                                         have q10 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.u) z.bar q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps z)))
                                         have q11 := Tropic.Step.cmp_link q6 (Scale.v z.r) z.bar q9 (@And.right _ _ (@on_r z)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                         have q12 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.h) (Scale.v z.G) q9) (@Iff.refl _) (@And.left _ _ (@on_h z))
                                         let q13 := Tropic.Op.sub q6 2 q3
                                         let q14 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q9) fun h => q3)) (Tropic.fork q6 3 (fun h => 2) (Tropic.fork q6 4
                                           (fun h => q13) fun h => Scale.v z.G)) }
                                         have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q14 1 q9 11 rfl rfl)
                                         have q16 := Tropic.Mag.ofUnit _ _ q7 _ (Tropic.Mag.negUnit _ _ _ q15)
                                         have q19 := fun (q17 : Tropic.Good q6 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q17)
                                         have q22 := Tropic.spot_intro q6 q14 5 (Scale.v z.G) 11 rfl rfl
                                         have q24 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v z.G) q9) (@Iff.refl _) (@And.left _ _ (@on_G z))
                                         have q25 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                         have q27 := fun (q4 : Tropic.Cmp q6 q7 q8 q9) => have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q9 11 rfl rfl) q4 q19
                                           (Tropic.Mag.rootMark q6 q7) :); have q21 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q8 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q20) (@Tropic.checked q6 q14 _ 11 rfl rfl) :);
                                           have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q6 q14 1 q9 11 rfl rfl) (And.right (@And.right _ _ (@on_G z))) (Tropic.Step.cmp_z _ _ _ _ q12) q21 :);
                                           have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q9 11 rfl rfl) _ _ q22 q24 q11 _ q23 q25 :); (Tropic.Mag.finish _ _ q26 :)
                                         have q32 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.rscale q6 q14 _ _ (@Tropic.spot_intro q6 q14 3 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 1 q9 11 rfl rfl) 1 2
                                           (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q14 q13 _ (@Tropic.spot_intro q6 q14 4 q13 11 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 2 q3 11 rfl rfl) _ _
                                           (@Tropic.spot_intro q6 q14 3 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                         have q34 := @Iff.mp _ (Tropic.Good q6 true true q13) (Tropic.Op.leSub q6 2 q3) (Scale.two_le z.sharp)
                                         have q35 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q14 4 q13 11 rfl rfl) q34
                                         have q38 := fun (q31 : ¬Tropic.Promo q6 true q9 q3) => have q33 := (Tropic.Lin.ofNotPromo q6 q14 q9 true q3 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q14 2 q3 11 rfl rfl) q31 :);
                                           have q36 := (Tropic.Lin.plus q6 q14 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q35 :);
                                           (Tropic.Lin.finish q6 q14 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q14 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                              (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 1 (@Tropic.checked q6 q14 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                                         have q39 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q38)
                                         have q41 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q14 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q3 11 rfl rfl) (Tropic.Step.cost_ub _ _ q27) q19 (Tropic.Mag.rootMark q6 q7)
                                         have q47 := fun (q1 : ¬(Much 2 1 q3 ∧ z.G ≤ z.sharp)) => have q30 := (fun (q28 : ¬Tropic.Cmp q6 q7 q3 q9) => q1 (@And.intro _ _ (@Iff.mpr _ _ (@Iff.refl _) q28) (And.right (@And.right _ _
                                           (@on_G z)))) :); have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q9 11 rfl rfl) (Classical.byContradiction q30)
                                           (Tropic.Step.cmp_link _ q7 _ _ q39 q11) (Tropic.Mag.rootMark q6 q7) :); have q42 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q40 _ q41) :);
                                           have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q8 11 rfl rfl) _ q42 (@Tropic.checked q6 q14 _ 11 rfl rfl) :); have q44 := (Tropic.Mag.marked q6 q14 q7 q3 (Tropic.Pack.spot
                                           (Nat.pow 11 0)) (Tropic.spot_intro q6 q14 0 q8 11 rfl rfl) q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q7 _ q15) _ q44 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) q27 q11 _ q45 (@Tropic.checked q6 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :)
                                         exact Classical.byContradiction q47)


theorem on_n : ((n z : ℝˢ) > 0) ∧ ((z.T : ℝˢ)^4 ≺ₐ[z.sharp.v] (z.n : ℝˢ)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q2 : (Hy ℝ) := hnatCast z.n
                                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                 have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.sharp) q2 (hnatCast z.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@bounds z))
                                                                                 have q8 := fun (q5 : Tropic.Good q4 true true q2) => have q6 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast z.n) q5 :); (Tropic.Step.cmp_z _ _ _ _ q7 q6 :)
                                                                                 have q9 := @Iff.mpr (q2 > 0) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) q8
                                                                                 have q10 := fun (q1 : (¬(q2 > 0 ∧ Much (Scale.v z.sharp) (hnatCast z.T ^ 4) q2) :)) => q1 (And.intro q9 (@And.right _ _ (@bounds z)))
                                                                                 exact Classical.byContradiction q10)

theorem on_p (p : HPrime) : z.Has p → z.u.Mod p.log := z.log_mod _

theorem n_pos : 0 < z.n := by
  have h : (0 : ℝˢ) < z.n := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Hy ℝ) := hnatCast z.n
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@on_n z)))
                                 exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))
  (suffices q0 : ∀ (capture : ℕ), (@LT.lt ℝ _ 0 (Nat.cast capture)) → @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture from (by
      set_option backward.isDefEq.respectTransparency false in
      have q19 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q17 := (fun (q2 : ShelfModel.Sample → ℕ)
        (q3 : Rep q1 z.n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast z.n) _ (fun i => Nat.cast (q2 i)) q4 q6 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q7 :); have q16 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q9.run i)))) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage ℕ 0) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q2 (q9.run i)) q11 (Rep.reidx q3 q9) :);
        have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q12 :); have q15 := (Transfer.finish _ _ q13 (fun (q14 : ShelfModel.Sample) => q0 _ (q10 q14)) :); (Transfer.doneBase q9.stage _ q15 :) :);
        (Transfer.dischargeProof _ _ _ h _ q8 q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q17 :)
      exact Transfer.doneClose _ _ q19); clear h; intro capture h)
  exact_mod_cast h

end Settings

/-- Final compatibility conditions on parameters. -/
structure Fits (a : Ambient) (s : Settings) : Prop where
  log_dg : s.u.Mod (hlog a.k.dg)
  rd : s.u.Mod a.k.rd
  kit : s.u.Mod (a.k.kitCost a.kit)
  ram (p : HPrime) : a.k.Ram p → s.Has p

/-- Station parameters before any cold/hot HX structure. -/
structure Params extends Ambient, Settings where
  fits : Fits toAmbient toSettings

namespace Params

variable (z : Params)

/-- Field matrix on lanes. -/
abbrev mat := z.k.mat z.L z.L

/-- Entropy unit from seed. -/
def ent : ℝˢ := z.k.dg * (hcard z.L) * z.n

/-- Height unit from seed. -/
def area : ℝˢ := z.ent * z.n

end Params

theorem Settings.lge (z : Settings) : 1 ≤ (hcard z.L : ℝˢ) := by
  have f := z.finite; have i := z.nonempty
  (suffices q0 : ∀ (capture : Type), (Finite capture) → (Nonempty capture) → @LE.le ℝ _ 1 (Nat.cast (Nat.card capture)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q10 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard z.L)
      have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q4 := (Transfer.tr_fact (IsHFinite z.L) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q21 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q19 := (fun (q7 : Reidx q5.stage)
        (q8 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run (q7.run i)))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage ℝ 1) :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 z.L) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard z.L) _ (fun i => Nat.card (q2 (q5.run (q7.run i))))
        (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard z.L)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q7.run i))))) q9
        (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q14 :); have q17 := (fun (q16 : ShelfModel.Sample) => q0 _ (q6 (q7.run q16)) (q8 q16) :);
        (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q15 q17) :) :); (Transfer.dischargeProof _ _ _ i _ (Transfer.tr_nonempty _ _ (Rep.reidx q3 q5)) q19 :) :); (Transfer.dischargeProof _ _ _ f _ q4 q21 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q22 :)
      exact Transfer.doneClose _ _ q24); clear f i; intro capture f i)
  let := f
  exact_mod_cast Nat.card_pos

end OAI.NumberTheory.RankCircuits.Square
