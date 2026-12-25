-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.SAM.SeedRay
public import OAI.NumberTheory.EllipticRank.SAM.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open scoped Clock
variable {c : Clock G} {I : NSA.Obj.{0}} {P B : ℝˢ}

abbrev Rays (c : Clock G) (I : NSA.Obj.{0}) := Deck c.q (Ray I)
abbrev Coeff (c : Clock G) (n : ℕˢ) := Deck c.q (HFin n)

def overlay (W : Rays c I) (b : Deck c.q (fixed ℕ)) : Ray I :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% (delta% ρ.1).2) → ℕ)) × (Fin
    (delta% (delta% (delta% ρ.1).1).2) → (((delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℝ) → ℕ) × (((delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℝ) → ℕ))) (fun ρ =>
    (((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → ℝ) → ℕ) × (((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → ℝ) → ℕ)) (fun ρ => (fun x =>
    ∑ i, (delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% ρ.1).2) i * (delta% ((delta% ρ.2) i).1) x, fun x => ∑ i, (delta% (delta% (delta% ρ.1).1).2) * (delta% (delta% ρ.1).2) i * (delta% ((delta% ρ.2) i).2) x)) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin (delta% (delta% ρ.1).2) → ℕ)) (fun ρ => Fin
    (delta% (delta% (delta% ρ.1).1).2) → (((delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℝ) → ℕ) × (((delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℝ) → ℕ)) (Rays c I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ)
    (fun ρ => Fin (delta% (delta% ρ.1).2) → ℕ) (Deck (Clock.q c) (fixed ℕ)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) b) W) (Ray I) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q6 := GermKit.U.standard Type
       have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.S c) q2) => have q49 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (Clock.q c) q4) =>
         have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :);
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin (Clock.q c)) _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i =>
         ℕ) q9 (@Transfer.tr_std q1 Type ℕ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q47 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Fin (q4 (q12.run i)) → ℕ)
         (q14 : Rep q12.stage b q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin (Clock.q c)) _ (fun i => Fin (q4 (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx q1 _ _ _ q4 q5 q12))) :); have q45 := (fun (q15 : ShelfModel.Sample → Type) (q16 : Rep q12.stage I q15) =>
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ q15 (@Transfer.Prog.models_empty q12.stage) q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℝ) _ (fun i => ℝ) q18
         (@Transfer.tr_std q12.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Page I) _ (fun i => q15 i → ℝ)
         (@Transfer.Prog.models_empty q12.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q21 (@Transfer.tr_std q12.stage Type ℕ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Meter I) _ (fun i => (q15 i → ℝ) → ℕ) (@Transfer.Prog.models_empty q12.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q6 _ (Meter I) _ (fun i => (q15 i → ℝ) → ℕ) q24 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Ray I) _ (fun i =>
         ((q15 i → ℝ) → ℕ) × ((q15 i → ℝ) → ℕ)) q17 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q44 := (fun (q29 : Reidx q12.stage) (q30 : (i : ShelfModel.Sample) → Fin (q4 (q12.run
         (q29.run i))) → ((q15 (q29.run i) → ℝ) → ℕ) × ((q15 (q29.run i) → ℝ) → ℕ)) (q31 : Rep q29.stage W q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ I _ (fun i => q15 (q29.run i))
         (@Transfer.Prog.models_empty q29.stage) (Rep.reidx q16 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q4 (q12.run (q29.run i))) q32 (Rep.reidx (Rep.reidx q5 q12) q29) :);
         have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ (fun i => q2 (q12.run (q29.run i))) q33 (Rep.reidx (Rep.reidx q3 q12) q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℕ) (Deck
         (Clock.q c) (fixed ℕ)) _ b _ (fun i => q13 (q29.run i)) q34 (Rep.reidx q14 q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) _ W _ q30 q35 q31 :);
         have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Page I) _ (fun i => q15 (q29.run i) → ℝ) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q32
         (@Transfer.tr_std _ Type ℝ))) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q37 (@Transfer.tr_std q29.stage Type ℕ) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Meter I) _ (fun i => (q15 (q29.run i) → ℝ) → ℕ) (@Transfer.Prog.models_empty q29.stage) q39 :); have q41 := (Transfer.Prog.models_push _
         (fun ρ => Type) q6 _ (Meter I) _ (fun i => (q15 (q29.run i) → ℝ) → ℕ) q40 q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :); have q43 := (@Transfer.Prog.fits q29.stage
         ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
         ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
         Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (Deck (Clock.q c) (fixed ℕ)) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) b) W)
         (Ray I) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q15 (q29.run i)⟩, q4 (q12.run (q29.run i))⟩, q2 (q12.run (q29.run i))⟩, q13 (q29.run i)⟩, q30 i⟩) q36 q42 :); (Transfer.doneBase q29.stage _ q43 :) :); (Transfer.discharge _ _
         (Rays c I) _ _ q28 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage (Type 1) Type) q45 :) :); (Transfer.discharge _ _ (Deck (Clock.q c) (fixed ℕ)) _ _ q11 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q51 :)
       exact Transfer.doneClose _ _ q53))

def bigger (c : Clock G) (n : ℕˢ) (B : ℝˢ) :=
  (c.q : ℝˢ) * (c.S * ((n:ℝˢ)+1) * B)

theorem Room.bigger (r : Room c B) {n : ℕˢ} (m : (n:ℝˢ) ≼ₐ[(c.S:ℝˢ)] 1) :
    Room c (bigger c n B) := by constructor <;> (first
                                                 | (set_option backward.isDefEq.respectTransparency false in
                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                    let q5 := Tropic.Step.two q4
                                                    have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q7 := Tropic.Step.one q4
                                                    have q9 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                                    have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q9 rfl
                                                    have q11 := Tropic.X.NF.scale q4 q7 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ)
                                                      (Tropic.X.NF.setup q4) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) 0 2 1 0 rfl (Tropic.Op.castRow q4 2) (Tropic.X.NF.one q4) q10
                                                    have q14 := fun (q2 : ¬Tropic.Cmp q4 q5 2 q7) => have q8 := (Tropic.X.D.small _ false _ false q7 _ (Tropic.X.NF.one q4) q2 :); have q12 := (Tropic.X.D.donePos _ _ _ _
                                                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q8 q10) q11 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q12) :)
                                                    have q17 := fun (q15 : Tropic.Good q4 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.of_zero _ _ true q15)
                                                    have q18 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17
                                                    let q19 : (Hy ℝ) := hnatCast (Clock.q c)
                                                    have q20 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q19 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                    let q21 : (Hy ℝ) := hnatCast (Clock.S c)
                                                    let q22 : (Hy ℝ) := hnatCast n + 1
                                                    let q23 := q21 * q22
                                                    let q24 := q23 * B
                                                    let q25 := q19 * q24
                                                    have q26 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19)
                                                                                          fun h => q21)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q22) fun h => q23) (Tropic.fork q4 6 (fun h => B) (Tropic.fork q4 7 (fun h => q24)
                                                      fun h => q25))) }) 1 q19 23 rfl rfl
                                                    have q27 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19)
                                                                                          fun h => q21)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q22) fun h => q23) (Tropic.fork q4 6 (fun h => B) (Tropic.fork q4 7 (fun h => q24)
                                                      fun h => q25))) }) 2 (Tropic.Step.cost q4 q19) 23 rfl rfl
                                                    let q28 := Tropic.Mag.join q4 q5 q19
                                                    have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q28)
                                                    have q30 := Tropic.Mag.weak _ _ _ q5 _ _ q26 _ _ q27 (Tropic.Step.cost_lb q4 q19) (Tropic.Step.cmp_z _ _ _ _ q20) q29
                                                    have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 23 rfl rfl) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))) _ q30
                                                    have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 23 rfl rfl))) _ q31
                                                    have q33 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19)
                                                                                          fun h => q21)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q22) fun h => q23) (Tropic.fork q4 6 (fun h => B) (Tropic.fork q4 7 (fun h => q24)
                                                      fun h => q25))) }) 0 q7 23 rfl rfl
                                                    have q34 := Tropic.checked q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19)
                                                                                       fun h => q21)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q22) fun h => q23) (Tropic.fork q4 6 (fun h => B) (Tropic.fork q4 7 (fun h => q24) fun h =>
                                                      q25))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 23 1))))))) 23 rfl rfl
                                                    have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ q26 q20 q18 _ q32 q34
                                                    have q36 := @Iff.mp _ (¬Tropic.Cmp q4 q19 q21 q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                                                    have q40 := fun (q38 : ¬Tropic.Good q4 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2) (Tropic.Step.sign_cover _ _ q38)
                                                    have q41 := Tropic.X.D.good _ _ q7 _ _ _ q11 (Classical.byContradiction q40)
                                                    have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                    have q43 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q41 q42) (Tropic.X.NF.one q4)
                                                    let q44 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast n) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                                    have q45 := Tropic.X.D.good q4 true q7 false (hnatCast n) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q44) (Tropic.X.NF.atom q4 (hnatCast n)) (Cash.NSARules.nat_nonneg n)
                                                    have q46 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q48 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                                    have q49 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q46 q47 q48
                                                    have q50 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q44) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                                      (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                    have q51 := Tropic.X.NF.add _ (hnatCast n) q7 q22 _ _ _ rfl (Tropic.X.NF.atom q4 (hnatCast n)) (Tropic.X.NF.one q4) q50
                                                    have q53 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                    have q54 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q47 q53
                                                    have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q59 := fun (q37 : ¬Tropic.Promo q4 true q7 q22) => have q52 := (Tropic.X.D.lack q4 q7 true q22 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ)
                                                      (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q44)) q51 q37 :);
                                                      have q55 := (Tropic.X.D.plus _ _ _ _ _ _ q45 (Tropic.X.D.negate _ _ _ _ _ q52 q49) q54 :); have q57 := (Tropic.X.D.doneNeg _ _ _ _ _ q55 (Tropic.X.NF.one q4) q56 :);
                                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17 (Tropic.Step.sign_zero _ _ q43 q57) :)
                                                    have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
                                                    have q61 := Tropic.Step.prod_nz q4 q21 q22 q23 rfl (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Step.cmp_link _ q5 _ _ q60 q18)
                                                    have q62 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19)
                                                                                          fun h => q21)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q22) fun h => q23) (Tropic.fork q4 6 (fun h => B) (Tropic.fork q4 7 (fun h => q24)
                                                      fun h => q25))) }) 3 q21 23 rfl rfl
                                                    have q63 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19)
                                                                                          fun h => q21)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q22) fun h => q23) (Tropic.fork q4 6 (fun h => B) (Tropic.fork q4 7 (fun h => q24)
                                                      fun h => q25))) }) 4 q22 23 rfl rfl
                                                    have q64 := Tropic.spot_intro q4 ({ base := 23, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q19) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q19)
                                                                                          fun h => q21)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q22) fun h => q23) (Tropic.fork q4 6 (fun h => B) (Tropic.fork q4 7 (fun h => q24)
                                                      fun h => q25))) }) 5 q23 23 rfl rfl
                                                    have q65 := Tropic.Mag.ofMul _ _ _ _ q62 _ _ q63 _ _ q64 (@Eq.refl (Hy ℝ) q23) q61
                                                    have q66 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q65)
                                                    have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 _ q28 _ (@Tropic.Mag.ofUnit q4 _ q28 _ (@Tropic.Mag.ofOne q4 _ _ q33)) 3) _ q66
                                                    let q69 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) B (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                                    have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                                    have q74 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q72 q73
                                                    have q75 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 B) (Tropic.X.NF.one q4) (Tropic.X.NF.atom q4 B) q74
                                                    have q76 := @Iff.mp (1 ≤ B) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 B)) (Tropic.Op.leSub q4 q7 B) (low r)
                                                    have q77 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q46 q72 q48
                                                    have q78 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q7 _ _ _ q75 q76) q77
                                                    have q79 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q72 q53
                                                    have q83 := fun (q68 : ¬Tropic.Promo q4 true q7 B) => have q70 := (Tropic.X.D.lack q4 q7 true B (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q69)
                                                      (Tropic.X.NF.atom q4 B) q68 :); have q80 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q70 q71) q78 q79 :); have q81 := (Tropic.X.D.doneNeg _ _ _ _ _ q80
                                                      (Tropic.X.NF.one q4) q56 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17 (Tropic.Step.sign_zero _ _ q43 q81) :)
                                                    have q84 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83)
                                                    have q85 := Tropic.Step.prod_nz q4 q23 B q24 rfl q61 (Tropic.Step.cmp_link _ q5 _ _ q84 q18)
                                                    have q86 := Tropic.Mag.ofMul _ _ _ _ q64 _ _ (@Tropic.spot_intro q4 _ 6 B 23 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 q24 23 rfl rfl) rfl q85
                                                    have q87 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q86)
                                                    have q88 := Tropic.Mag.ofUnit _ _ q28 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofMul q4 _ q19 _ q26 q24 _ (@Tropic.spot_intro q4 _ 7 q24 23 rfl rfl) q25 _
                                                      (@Tropic.spot_intro q4 _ 8 q25 23 rfl rfl) rfl (@Tropic.Step.prod_nz q4 q19 q24 q25 rfl (Tropic.Step.cmp_z _ _ _ _ q20) q85)))
                                                    have q89 := Tropic.Mag.plus _ _ _ _ q67 _ (Tropic.Mag.plus _ _ _ _ q87 _ q88)
                                                    have q93 := fun (q91 : ¬Tropic.Good q4 true false q22) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q59) (Tropic.Step.sign_cover _ _ q91)
                                                    have q94 := Tropic.Step.prod_sign q4 q21 q22 q23 rfl false false (Cash.NSARules.nat_nonneg (Clock.S c)) (Classical.byContradiction q93)
                                                    have q97 := fun (q95 : ¬Tropic.Good q4 true false B) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q83) (Tropic.Step.sign_cover _ _ q95)
                                                    have q98 := Tropic.Step.prod_sign q4 q23 B q24 rfl false false q94 (Classical.byContradiction q97)
                                                    have q99 := Tropic.Step.prod_sign q4 q19 q24 q25 rfl false false (Cash.NSARules.nat_nonneg (Clock.q c)) q98
                                                    let q101 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                                    have q102 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q4) q101
                                                    have q103 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
                                                    have q104 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q44
                                                    have q105 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q21 _ _ _ 1 q104
                                                    have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
                                                    have q107 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q101) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                                      (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) q44))
                                                    have q108 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q103 q106 q107
                                                    let q109 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) q44))
                                                      (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q101)
                                                    have q110 := Tropic.X.NF.mul q4 q21 q22 q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q101) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ)
                                                      (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q44)) q109 rfl
                                                      (Tropic.X.NF.atom q4 q21) q51 q108
                                                    have q111 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q69
                                                    have q112 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) (hnatCast n) _ _ _ 1 q111
                                                    have q113 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q21 _ _ _ 1 q112
                                                    have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
                                                    have q115 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q21 _ _ _ 1 q111
                                                    have q116 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q115 rfl
                                                    let q117 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (hnatCast n) (nat_lit 1) q69)
                                                    have q118 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q117) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                                      (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) q69))
                                                    have q119 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q114 q116 q118
                                                    let q120 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q117) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                                                      (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) q69))
                                                    have q121 := Tropic.X.NF.mul q4 q23 B q24 q109 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q69) q120 rfl q110 (Tropic.X.NF.atom q4 B) q119
                                                    have q122 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q117
                                                    have q123 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q19 _ _ _ 1 q122
                                                    have q124 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
                                                    have q125 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) q69)
                                                    have q126 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) q19 _ _ _ 1 q125
                                                    have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q126 (@Eq.refl Bool true)
                                                    have q128 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q117))
                                                      (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21
                                                      (nat_lit 1) q69)))
                                                    have q129 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q124 q127 q128
                                                    have q130 := Tropic.X.NF.mul q4 q19 q24 q25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.eps
                                                      (Hy ℝ) (Tropic.X.NF.setup q4)))) q120 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                                      (Tropic.X.NF.setup q4) q19 (nat_lit 1) q117)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.pre
                                                      (Hy ℝ) (Tropic.X.NF.setup q4) q21 (nat_lit 1) q69)))) rfl (Tropic.X.NF.atom q4 q19) q121 q129
                                                    have q131 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q117) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q132 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q131 q73
                                                    have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21
                                                      (nat_lit 1) q69)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q134 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q132 q133 q73
                                                    have q135 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q7 q25) (Tropic.X.NF.one q4) q130 q134
                                                    have q140 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q117))
                                                    have q141 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q56 q140
                                                    have q142 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) q117))
                                                      (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q21
                                                      (nat_lit 1) q69)))
                                                    have q143 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q141 q142
                                                    have q145 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q131 q133 q48
                                                    have q149 := Tropic.Step.prod_nz q4 q19 q24 q25 rfl (Tropic.Step.cmp_z _ _ _ _ q20) q85
                                                    have q155 := fun (q1 : ¬1 ≤ SAM.bigger c n B) => have q138 := (fun (q136 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q7 q25)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q7 q25)
                                                      (@Tropic.Step.sign_cover q4 _ q136)) :); have q139 := (Tropic.X.D.good _ _ q25 _ _ _ q135 (Classical.byContradiction q138) :); have q148 := (fun (q90 : ¬Tropic.Cmp q4 q5 q25 q7) =>
                                                      have q100 := (Tropic.X.D.small _ true _ true q7 _ (Tropic.X.NF.one q4) q90 :); have q144 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q100 q46) q139 q143 :);
                                                      have q146 := (Tropic.Step.sign_zero _ _ q99 (Tropic.X.D.doneNeg _ _ _ _ _ q144 q130 q145) :); (Tropic.Step.prod_nz q4 q19 q24 q25 rfl (Tropic.Step.cmp_z _ _ _ _ q20) q85 q146 :) :);
                                                      have q150 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 8 q25 23 rfl rfl) _ _ q33 (Classical.byContradiction q148) q149 q29 :); have q151 := (Tropic.Mag.plus _ _ _ _
                                                      (@Tropic.Mag.weak q4 _ q28 q5 q7 _ q33 B _ (@Tropic.spot_intro q4 _ 6 B 23 rfl rfl) q84 q18 q29) _ q150 :); have q152 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q28 _
                                                      (@Tropic.Mag.strong q4 _ q28 q5 q7 _ q33 q19 _ q26 q20 q18) _ (@Tropic.Mag.weak q4 _ q28 q5 q7 _ q33 q22 _ q63 q60 q18 q29)) _ q151 :);
                                                      have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ q33 _ _ (@Tropic.spot_intro q4 _ 3 q21 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))) q18 _
                                                      (Tropic.Mag.plus _ _ _ _ q89 _ q152) (@Tropic.checked q4 _ _ 23 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q153) :)
                                                    exact Classical.byContradiction q155)
                                                 | (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 : (Hy ℝ) := hnatCast (Clock.S c)
                                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                    let q6 := Tropic.Step.two q5
                                                    have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q8 := Tropic.Step.one q5
                                                    have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                    have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                                                    have q12 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ)
                                                      (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
                                                    have q15 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _
                                                      (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
                                                    have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
                                                    have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18
                                                    have q20 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) q2 q8) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                                                    let q21 : (Hy ℝ) := hnatCast n + 1
                                                    let q22 := q2 * q21
                                                    let q23 := q22 * B
                                                    let q24 := hnatCast (Clock.q c) * q23
                                                    have q25 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 1 q2 29 rfl rfl
                                                    have q26 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 2 (Tropic.Step.cost q5 q2) 29 rfl rfl
                                                    let q27 := Tropic.Mag.join q5 (hnatCast (Clock.q c)) q2
                                                    have q28 := Tropic.Mag.weak _ _ _ q6 _ _ q25 _ _ q26 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.twoMark q5 q27)
                                                    have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q2 _ (@Tropic.spot_intro q5 _ 2 _ 29 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 (@Tropic.Mag.rootMark q5 _))) _ q28
                                                    have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 29 rfl rfl))) _ q29
                                                    have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                      (@Clock.S_trigger G c))) q19 _ q30 (@Tropic.checked q5 _ _ 29 rfl rfl)
                                                    have q39 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 5 q22 29 rfl rfl
                                                    have q40 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 6 B 29 rfl rfl
                                                    have q41 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 7 q23 29 rfl rfl
                                                    have q48 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q27)
                                                    have q53 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (hnatCast (Clock.q c)) q8) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
                                                    have q54 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 8 (hnatCast (Clock.q c)) 29 rfl rfl
                                                    have q55 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 10 (Tropic.Step.cost q5 (hnatCast
                                                      (Clock.q c))) 29 rfl rfl
                                                    have q56 := Tropic.Mag.weak _ _ _ q6 _ _ q54 _ _ q55 (Tropic.Step.cost_lb q5 (hnatCast (Clock.q c))) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q5 q27)
                                                    have q61 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 4 q21 29 rfl rfl
                                                    have q62 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 0 q8 29 rfl rfl
                                                    have q72 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf
                                                      (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast n) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                                    have q73 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast n)
                                                      (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                                    have q74 := Tropic.X.NF.add _ (hnatCast n) q8 q21 _ _ _ rfl (Tropic.X.NF.atom q5 (hnatCast n)) (Tropic.X.NF.one q5) q73
                                                    have q80 := Tropic.spot_intro q5 ({ base := 29, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q2)
                                                                                          (Tropic.fork q5 3 (fun h => q24) fun h => q21))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q22) (Tropic.fork q5 6 (fun h => B) fun h => q23))
                                                      (Tropic.fork q5 8 (fun h => hnatCast (Clock.q c)) (Tropic.fork q5 9 (fun h => hnatCast n) fun h => Tropic.Step.cost q5 (hnatCast (Clock.q c))))) }) 9 (hnatCast n) 29 rfl rfl
                                                    have q87 := fun (q1 : ¬Grow q2 (SAM.bigger c n B) 1) => have q34 := (fun (q32 : Tropic.Good q5 false false q22) => have q33 := (Tropic.Step.prod_right q5 (hnatCast (Clock.q c)) q23 q24 rfl
                                                      (Tropic.Step.prod_left q5 q22 B q23 rfl q32) :); (Tropic.Step.cmp_z q5 q2 q24 q8 q1 q33 :) :); have q35 := (Tropic.Mag.ofMul _ _ _ _ q25 _ _
                                                      (@Tropic.spot_intro q5 _ 4 q21 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 q22 29 rfl rfl) rfl q34 :); have q38 := (fun (q36 : Tropic.Good q5 false false q23) =>
                                                      have q37 := (Tropic.Step.prod_right q5 (hnatCast (Clock.q c)) q23 q24 rfl q36 :); (Tropic.Step.cmp_z q5 q2 q24 q8 q1 q37 :) :); have q42 := (Tropic.Mag.ofMul _ _ _ _ q39 _ _ q40 _ _ q41
                                                      (@Eq.refl (Hy ℝ) q23) q38 :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q42) _ (@Tropic.Mag.ofUnit q5 _ q27 _ (@Tropic.Mag.ofMul q5 _ _ _
                                                      (@Tropic.spot_intro q5 _ 8 _ 29 rfl rfl) q23 _ q41 q24 _ (@Tropic.spot_intro q5 _ 3 q24 29 rfl rfl) rfl (@Tropic.Step.cmp_z q5 q2 q24 q8 q1))) :); have q44 := (Tropic.Mag.plus _ _ _ _
                                                      (Tropic.Mag.ofUnit _ _ q27 _ q35) _ q43 :); have q47 := (fun (q45 : Tropic.Good q5 false false B) => have q46 := (Tropic.Step.prod_right q5 (hnatCast (Clock.q c)) q23 q24 rfl
                                                      (Tropic.Step.prod_right q5 q22 B q23 rfl q45) :); (Tropic.Step.cmp_z q5 q2 q24 q8 q1 q46 :) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (@Tropic.spot_intro q5 _ 0 q8 29 rfl rfl)
                                                      (mod r) q47 q48 :); have q52 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.times q5 _ q27 _ (@Tropic.Mag.marked q5 _ q27 _ _ (@Tropic.spot_intro q5 _ 10 _ 29 rfl rfl)
                                                      (@Tropic.Mag.leftMark q5 q27 _ q2 (Tropic.Mag.rootMark q5 q27))) 2) :); have q60 := (fun (q57 : Tropic.Good q5 false false q21) => have q58 := (Tropic.Step.prod_left q5 q22 B q23 rfl
                                                      (Tropic.Step.prod_right q5 q2 q21 q22 rfl q57) :); have q59 := (Tropic.Step.prod_right q5 (hnatCast (Clock.q c)) q23 q24 rfl q58 :); (Tropic.Step.cmp_z q5 q2 q24 q8 q1 q59 :) :);
                                                      have q69 := (fun (q51 : Tropic.Cmp q5 q6 q21 q8) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q61 _ _ q62 q51 q60 (Tropic.Mag.twoMark q5 q27) :); have q64 := (Tropic.Mag.plus _ _ _ _
                                                      (@Tropic.Mag.strong q5 _ q27 q6 q8 _ (@Tropic.spot_intro q5 _ 0 q8 29 rfl rfl) _ _ q54 q53 q19) _ q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q56 2) _ q64 :);
                                                      have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q44) _ (Tropic.Mag.plus _ _ _ _ q52 _ q65) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                      (@Tropic.spot_intro q5 _ 0 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 q24 29 rfl rfl) q1 q19 _ q66 (@Tropic.checked q5 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _
                                                      (Tropic.Mag.joinOut _ _ _ _ q31 q67) :) :); have q70 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q69 :); have q78 := (fun (q50 : ¬Tropic.Cmp q5 q6 q21 (hnatCast n)) =>
                                                      have q71 := (Tropic.X.D.small q5 false q21 false (hnatCast n) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast n)
                                                      (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 (hnatCast n)) q50 :); have q75 := (Tropic.X.D.donePos _ _ _ _
                                                      (Tropic.X.D.plus _ _ _ _ _ _ q70 q71 q72) q74 :); have q76 := (Tropic.Step.prod_left q5 q22 B q23 rfl (Tropic.Step.prod_right q5 q2 q21 q22 rfl q75) :);
                                                      have q77 := (Tropic.Step.prod_right q5 (hnatCast (Clock.q c)) q23 q24 rfl q76 :); (Tropic.Step.cmp_z q5 q2 q24 q8 q1 q77 :) :); have q79 := (Tropic.Step.cmp_link _ _ _ _
                                                      (Classical.byContradiction q78) q60 :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ q62 m q79 q48 :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.times q5 _ q27 _
                                                      (@Tropic.Mag.marked q5 _ q27 _ _ q55 (@Tropic.Mag.leftMark q5 q27 _ q2 (Tropic.Mag.rootMark q5 q27))) 2) :); have q83 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q82) _
                                                      (@Tropic.Mag.plus q5 _ q27 _ (Tropic.Mag.times _ _ _ _ q56 2) _ (@Tropic.Mag.plus q5 _ q27 _ (@Tropic.Mag.strong q5 _ q27 q6 q8 _ q62 _ _ q54 q53 q19) _
                                                      (@Tropic.Mag.weak q5 _ q27 q6 q21 _ q61 _ _ q80 (Classical.byContradiction q78) q60 (Tropic.Mag.twoMark q5 q27)))) :); have q84 := (Tropic.Mag.plus _ _ _ _
                                                      (Tropic.Mag.plus _ _ _ _ q29 _ q44) _ q83 :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q8 29 rfl rfl) _ _
                                                      (@Tropic.spot_intro q5 _ 3 q24 29 rfl rfl) q1 q19 _ q84 (@Tropic.checked q5 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q85) :)
                                                    exact Classical.byContradiction q87))

private theorem sum_uniform {n : ℕ} {f : Fin n → ℝ} {b : ℝ} (h : ∀ i, f i ≤ b) :
    ∑ i, f i ≤ n * b := by simpa using Finset.sum_le_card_nsmul Finset.univ f b (fun i _ => h i)

set_option maxHeartbeats 4000000 in
private theorem raw {W : Rays c I} (pose : ∀ i, Pose c P B (W i))
    (n : ℕˢ) (b : Deck c.q (fixed ℕ)) (cap : ∀ i, b i ≤ n+1) :
    Pose c P (bigger c n B) (overlay W b) := by
  constructor

  · intro x hx
    have h := fun i => (pose i).left hx
    (suffices q0 : ∀ (capture : ℕ), ∀ (x15 : Fin capture → ℕ), ∀ (x16 : ℕ), (∀ (i : Fin capture), @LE.le ℕ _ (x15 i) (@HAdd.hAdd ℕ ℕ ℕ _ x16 (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) → ∀ {I : Type} {W : Fin capture → ((I → ℝ) → ℕ) × ((I → ℝ) → ℕ)} {x : I → ℝ} {B : ℝ} (capture_1 : ℕ), (∀ (i : Fin capture), Nat.cast ((W i).1 x) ≤ B * Nat.cast capture_1) → ∀ (capture_2 : ℕ), Nat.cast
       ((fun x => ∑ i, capture_2 * x15 i * (W i).1 x, fun x => ∑ i, capture_2 * x15 i * (W i).2 x).1 x) ≤ Nat.cast capture * (Nat.cast capture_2 * (Nat.cast x16 + 1) * B) * Nat.cast capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q92 := @instMulHy._proof_1 ℝ Real.instMul B (hnatCast (Clock.M c))
        have q94 := @hnatCast._proof_1 ℝ Real.instNatCast (Clock.M c)
        have q105 := @hnatCast._proof_1 ℝ Real.instNatCast (ieval (ifst (overlay W b)) x)
        have q106 := @ieval._proof_1 (Page I) (fixed ℕ) (ifst (overlay W b)) x
        have q164 := fun (q113 : ShelfModel.Stage) => have q162 := (fun (q114 : ShelfModel.Sample → ℕ) (q115 : Rep q113 (Clock.S c) q114) => have q160 := (fun (q116 : ShelfModel.Sample → ℕ) (q117 : Rep q113 (Clock.q c) q116) =>
          have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q116 (@Transfer.Prog.models_empty q113) q117 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q118 :);
          have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q116 i)) (@Transfer.Prog.models_empty q113) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q120 (@Transfer.tr_std q113 Type ℕ) :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q121 :); have q158 := (fun (q123 : Reidx q113)
          (q124 : (i : ShelfModel.Sample) → Fin (q116 (q123.run i)) → ℕ) (q125 : Rep q123.stage b q124) => have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q116
          (q123.run i))) (@Transfer.Prog.models_empty q123.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q123.stage)
          (@Rep.reidx q113 _ _ _ q116 q117 q123))) :); have q156 := (fun (q126 : ShelfModel.Sample → Type) (q127 : Rep q123.stage I q126) => have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q126
          (@Transfer.Prog.models_empty q123.stage) q127 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q129 (@Transfer.tr_std q123.stage Type ℝ) :);
          have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q126 i → ℝ)
          (@Transfer.Prog.models_empty q123.stage) q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q132 (@Transfer.tr_std q123.stage Type ℕ) :);
          have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q126 i → ℝ) → ℕ)
          (@Transfer.Prog.models_empty q123.stage) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q126 i → ℝ) → ℕ) q135 q134 :);
          have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Ray I) _ (fun i =>
          ((q126 i → ℝ) → ℕ) × ((q126 i → ℝ) → ℕ)) q128 q137 :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q138 :); have q155 := (fun (q140 : Reidx q123.stage) (q141 : (i : ShelfModel.Sample) → Fin (q116
          (q123.run (q140.run i))) → ((q126 (q140.run i) → ℝ) → ℕ) × ((q126 (q140.run i) → ℝ) → ℕ)) (q142 : Rep q140.stage W q141) => have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q126
          (q140.run i)) (@Transfer.Prog.models_empty q140.stage) (Rep.reidx q127 q140) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q116 (q123.run (q140.run i))) q143 (Rep.reidx
          (Rep.reidx q117 q123) q140) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ (fun i => q114 (q123.run (q140.run i))) q144 (Rep.reidx (Rep.reidx q115 q123) q140) :);
          have q146 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℕ) (Deck (Clock.q c) (fixed ℕ)) _ b _ (fun i => q124 (q140.run i)) q145 (Rep.reidx q125 q140) :); have q147 := (Transfer.Prog.models_push _ (fun ρ =>
          Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) _ W _ q141 q146 q142 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q126 (q140.run i) → ℝ)
          (@Transfer.Prog.models_empty q140.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q143 (@Transfer.tr_std _ Type ℝ))) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q148 (@Transfer.tr_std q140.stage Type ℕ) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q126 (q140.run i) → ℝ) → ℕ) (@Transfer.Prog.models_empty q140.stage) q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (Meter I) _ (fun i => (q126 (q140.run i) → ℝ) → ℕ) q151 q150 :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q152 :); have q154 := (@Transfer.Prog.fits q140.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
          ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
          Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (Deck (Clock.q c) (fixed ℕ)) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I)
          (Clock.q c)) (Clock.S c)) b) W) (Ray I) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q126 (q140.run i)⟩, q116 (q123.run (q140.run i))⟩, q114 (q123.run (q140.run i))⟩, q124 (q140.run i)⟩, q141 i⟩) q147 q153 :);
          (Transfer.doneBase q140.stage _ q154 :) :); (Transfer.discharge _ _ (Rays c I) _ _ q139 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123.stage (Type 1) Type) q156 :) :); (Transfer.discharge _ _ (Deck
          (Clock.q c) (fixed ℕ)) _ _ q122 q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type ℕ) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type ℕ) q162 :)
        have q180 := @instMulHy._proof_1 ℝ Real.instMul (bigger c n B) (hnatCast (Clock.M c))
        have q181 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (Clock.q c)) (hnatCast (Clock.S c) * (hnatCast n + 1) * B)
        have q182 := @hnatCast._proof_1 ℝ Real.instNatCast (Clock.q c)
        have q185 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (Clock.S c) * (hnatCast n + 1)) B
        have q186 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (Clock.S c)) (hnatCast n + 1)
        have q187 := @hnatCast._proof_1 ℝ Real.instNatCast (Clock.S c)
        have q190 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast n) 1
        have q226 := fun (q1 : ShelfModel.Stage) => have q224 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.q c) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin
          (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q6 (@Transfer.tr_std q1 Type ℕ) :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q222 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q2 (q9.run i)) → ℕ) (q11 : Rep q9.stage b q10) => have q220 := (fun
          (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage n q12) => have q31 := (fun (q14 : NSA.Obj.El (HFin (Clock.q c))) (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q15.run i))))
          (q17 : Rep q15.stage q14 q16) => have q18 := (@ieval._proof_1 (HFin (Clock.q c)) (fixed ℕ) b q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q9.run (q15.run i)))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℕ) _ (fun i => ℕ) q21 (@Transfer.tr_std q15.stage Type ℕ) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin (Clock.q c)) (fixed ℕ)) _ b _ (fun i => q10 (q15.run i)) q22 (Rep.reidx q11 q15) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin (Clock.q c)) _ q14 _ q16 q23 q17 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval b q14) _ (fun i => q10 (q15.run i) (q16 i))
          (@Transfer.Prog.models_empty q15.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx q13 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q26 (@Transfer.tr_std q15.stage ℕ 1) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat n 1) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q12 (q15.run i) + 1) q25 q28 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q29 :) :); have q32 := (@Transfer.tr_all q9.stage (HFin (Clock.q c)) (fun i => Fin (q2 (q9.run i))) (fun i => ieval b i ≤ n + 1) (fun i i_1 => q10 i i_1 ≤ q12 i + 1) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q9))) q31 :); have q219 := (fun (q33 : Reidx q9.stage) (q34 : ∀ (i : ShelfModel.Sample) (i_1 : Fin (q2 (q9.run
          (q33.run i)))), q10 (q33.run i) i_1 ≤ q12 (q33.run i) + 1) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q9.run (q33.run i))))
          (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q9) q33))) :);
          have q217 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q33.stage I q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q35 (@Transfer.Prog.models_empty q33.stage) q36 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q38 (@Transfer.tr_std q33.stage Type ℝ) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q35 i → ℝ) (@Transfer.Prog.models_empty q33.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q33.stage Type ℕ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q35 i → ℝ) → ℕ) (@Transfer.Prog.models_empty q33.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i =>
          (q35 i → ℝ) → ℕ) q44 q43 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Ray I) _ (fun i =>
          ((q35 i → ℝ) → ℕ) × ((q35 i → ℝ) → ℕ)) q37 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q216 := (fun (q49 : Reidx q33.stage) (q50 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q33.run
          (q49.run i)))) → ((q35 (q49.run i) → ℝ) → ℕ) × ((q35 (q49.run i) → ℝ) → ℕ)) (q51 : Rep q49.stage W q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q35 (q49.run i))
          (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q36 q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q52 (@Transfer.tr_std q49.stage Type ℝ) :);
          have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q215 := (fun (q55 : Reidx q49.stage) (q56 : (i : ShelfModel.Sample) → q35 (q49.run (q55.run i)) → ℝ) (q57 : Rep q55.stage x q56) =>
          have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q33) q49) q55 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q9.run (q33.run (q49.run (q55.run i)))))
          (@Transfer.Prog.models_empty q55.stage) q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q63 :); have q191 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q33) q49) q55 :); have q213 := (fun
          (q58 : ShelfModel.Sample → ℝ) (q59 : Rep q55.stage B q58) => have q211 := (fun (q60 : ShelfModel.Sample → ℕ) (q61 : Rep q55.stage (Clock.M c) q60) => have q99 := (fun (q65 : NSA.Obj.El (HFin (Clock.q c))) (q66 : Reidx q55.stage)
          (q67 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q33.run (q49.run (q55.run (q66.run i))))))) (q68 : Rep q66.stage q65 q67) => have q69 := (@hnatCast._proof_1 ℝ Real.instNatCast (ieval (ifst (ieval W q65)) x) :);
          have q70 := (@ieval._proof_1 (Page I) (fixed ℕ) (ifst (ieval W q65)) x :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q36 q49) q55) q66 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
          (fun i => q35 (q49.run (q55.run (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q72
          (@Transfer.tr_std q66.stage Type ℝ) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q35
          (q49.run (q55.run (q66.run i))) → ℝ) (@Transfer.Prog.models_empty q66.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q75
          (@Transfer.tr_std q66.stage Type ℕ) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q9.run (q33.run (q49.run (q55.run (q66.run i)))))))
          (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ _ _ _ _ q62 q66))) :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ) (@Transfer.Prog.models_empty q66.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q76) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _
          (fun i => (q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ) q78 q79 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (Ray I) _ (fun i => ((q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ) × ((q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ)) q77 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin (Clock.q c))
          (Ray I)) _ W _ (fun i => q50 (q55.run (q66.run i))) q82 (@Rep.reidx _ _ _ W _ (@Rep.reidx _ _ _ W q50 q51 q55) q66) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin (Clock.q c)) _ q65 _ q67 q83 q68 :);
          have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin (Clock.q c)) (Ray I) W q65) _ q84 :); have q86 := (@Transfer.Prog.models_push q66.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj
          (Meter I) (Meter I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Meter I)) (Meter I))
          (ieval W q65) (fun i => ⟨⟨PUnit.unit, (q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ⟩, (q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ⟩) (fun i => q50 (q55.run (q66.run i)) (q67 i)) q80 q85 :);
          have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (Meter I) (Meter I) (ieval W q65)) _ q86 :); have q88 := (@Transfer.Prog.models_push q66.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
          (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Page I)) (fixed ℕ)) (ifst
          (ieval W q65)) (fun i => ⟨⟨PUnit.unit, q35 (q49.run (q55.run (q66.run i))) → ℝ⟩, ℕ⟩) (fun i => (q50 (q55.run (q66.run i)) (q67 i)).1) q76 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ (fun i =>
          q56 (q66.run i)) q88 (Rep.reidx q57 q66) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (ifst (ieval W q65)) x) _ (fun i => (q50 (q55.run (q66.run i)) (q67 i)).1 (q56 (q66.run i)))
          (@Transfer.Prog.models_empty q66.stage) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q89) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (ieval (ifst (ieval W q65)) x)) _ (fun i => Nat.cast ((q50
          (q55.run (q66.run i)) (q67 i)).1 (q56 (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q90) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ B _ (fun i => q58
          (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q59 q66) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q60 (q66.run i)) (@Transfer.Prog.models_empty q66.stage)
          (Rep.reidx q61 q66) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.M c)) _ (fun i => Nat.cast (q60 (q66.run i))) q93 (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q95) :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (B * hnatCast (Clock.M c)) _ (fun i => q58 (q66.run i) * Nat.cast (q60 (q66.run i))) q91 (Transfer.Prog.rep_read _ _ _ _ _ q92 _ q96) :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q97 :) :); have q100 := (@Transfer.tr_all q55.stage (HFin (Clock.q c)) (fun i => Fin (q2 (q9.run (q33.run (q49.run (q55.run i)))))) (fun i => hnatCast (ieval (ifst
          (ieval W i)) x) ≤ B * hnatCast (Clock.M c)) (fun i i_1 => Nat.cast ((q50 (q55.run i) i_1).1 (q56 i)) ≤ q58 i * Nat.cast (q60 i)) q64 q99 :); have q210 := (fun (q101 : Reidx q55.stage) (q102 : ∀ (i : ShelfModel.Sample) (i_1 : Fin
          (q2 (q9.run (q33.run (q49.run (q55.run (q101.run i))))))), Nat.cast ((q50 (q55.run (q101.run i)) i_1).1 (q56 (q101.run i))) ≤ q58 (q101.run i) * Nat.cast (q60 (q101.run i))) => have q107 := (Rep.reidx (Rep.reidx
          (Rep.reidx q36 q49) q55) q101 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q35 (q49.run (q55.run (q101.run i)))) (@Transfer.Prog.models_empty q101.stage) q107 :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q108 (@Transfer.tr_std q101.stage Type ℝ) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q35 (q49.run (q55.run (q101.run i))) → ℝ) (@Transfer.Prog.models_empty q101.stage) q110 :);
          have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q111 (@Transfer.tr_std q101.stage Type ℕ) :); have q165 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
          (@Rep.reidx _ _ _ b q10 q11 q33) q49) q55) q101 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q9.run (q33.run (q49.run (q55.run (q101.run i)))))) q108
          (@Rep.reidx _ _ _ _ _ q62 q101) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q35 (q49.run (q55.run (q101.run i))) → ℝ) → ℕ)
          (@Transfer.Prog.models_empty q101.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q112) :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q112 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q35 (q49.run (q55.run (q101.run i))) → ℝ) → ℕ) q171 q172 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _ q182 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q101.stage) (@Rep.reidx _ _ _ _ _ q62 q101)) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.q c)) _ (fun i => Nat.cast (q2 (q9.run (q33.run (q49.run (q55.run
          (q101.run i))))))) (@Transfer.Prog.models_empty q101.stage) q183 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q33.run (q49.run (q55.run (q101.run i)))))
          (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q191 q101) :); have q193 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q12 (q33.run (q49.run (q55.run (q101.run i)))))) (@Transfer.Prog.models_empty q101.stage) q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i =>
          1) q194 (@Transfer.tr_std q101.stage ℝ 1) :); have q208 := (fun (q103 : ShelfModel.Sample → ℕ) (q104 : Rep q101.stage (Clock.S c) q103) => have q167 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Clock.S c) _ q103 q166 q104 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℕ) (Deck (Clock.q c) (fixed ℕ)) _ b _ (fun i => q10 (q33.run (q49.run (q55.run (q101.run i))))) q167 q165 :);
          have q169 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) _ W _ (fun i => q50 (q55.run (q101.run i))) q168 (@Rep.reidx _ _ _ W _
          (@Rep.reidx _ _ _ W q50 q51 q55) q101) :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q164) _ q169 :); have q174 := (@Transfer.Prog.models_push q101.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 × ρ.2) (ProdObj (Meter I) (Meter I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
          (Meter I)) (Meter I)) (overlay W b) (fun i => ⟨⟨PUnit.unit, (q35 (q49.run (q55.run (q101.run i))) → ℝ) → ℕ⟩, (q35 (q49.run (q55.run (q101.run i))) → ℝ) → ℕ⟩) (fun i => (fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run
          (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).1 x, fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).2 x)) q173 q170 :);
          have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (Meter I) (Meter I) (overlay W b)) _ q174 :); have q176 := (@Transfer.Prog.models_push q101.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
          (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Page I)) (fixed ℕ)) (ifst
          (overlay W b)) (fun i => ⟨⟨PUnit.unit, q35 (q49.run (q55.run (q101.run i))) → ℝ⟩, ℕ⟩) (fun i => (fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).1 x, fun x =>
          ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).2 x).1) q112 q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ (fun i => q56
          (q101.run i)) q176 (Rep.reidx q57 q101) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (ifst (overlay W b)) x) _ (fun i => (fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run
          (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).1 x, fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).2 x).1 (q56 (q101.run i)))
          (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q177) :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (ieval (ifst (overlay W b)) x)) _ (fun i => Nat.cast
          ((fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).1 x, fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run
          (q101.run i)) i_1).2 x).1 (q56 (q101.run i)))) (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q105 _ q178) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ q103
          (@Transfer.Prog.models_empty q101.stage) q104 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.S c)) _ (fun i => Nat.cast (q103 i)) (@Transfer.Prog.models_empty q101.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q187 _ q188) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n + 1) _ (fun i => Nat.cast (q12 (q33.run (q49.run (q55.run (q101.run i))))) + 1) q189
          (Transfer.Prog.rep_read _ _ _ _ _ q190 _ q195) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.S c) * (hnatCast n + 1)) _ (fun i => Nat.cast (q103 i) * (Nat.cast (q12 (q33.run (q49.run
          (q55.run (q101.run i))))) + 1)) (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q186 _ q196) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ B _ (fun i => q58 (q101.run i)) q197
          (Rep.reidx q59 q101) :); have q199 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.S c) * (hnatCast n + 1) * B) _ (fun i => Nat.cast (q103 i) * (Nat.cast (q12 (q33.run (q49.run (q55.run
          (q101.run i))))) + 1) * q58 (q101.run i)) q184 (Transfer.Prog.rep_read _ _ _ _ _ q185 _ q198) :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (bigger c n B) _ (fun i => Nat.cast (q2 (q9.run (q33.run (q49.run
          (q55.run (q101.run i)))))) * (Nat.cast (q103 i) * (Nat.cast (q12 (q33.run (q49.run (q55.run (q101.run i))))) + 1) * q58 (q101.run i))) (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q181 _ q199) :);
          have q201 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.M c)) _ (fun i => Nat.cast (q60 (q101.run i))) q200 (@Transfer.Prog.rep_read _ _ _ _ _ _ q94 _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q101.stage) (@Rep.reidx _ _ _ _ q60 q61 q101))) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (bigger c n B * hnatCast (Clock.M c)) _ (fun i => Nat.cast
          (q2 (q9.run (q33.run (q49.run (q55.run (q101.run i)))))) * (Nat.cast (q103 i) * (Nat.cast (q12 (q33.run (q49.run (q55.run (q101.run i))))) + 1) * q58 (q101.run i)) * Nat.cast (q60 (q101.run i))) q179
          (Transfer.Prog.rep_read _ _ _ _ _ q180 _ q201) :); have q203 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q202 :); have q206 := (fun (q204 : ShelfModel.Sample) => q0 _ _ _ (q34 (q49.run (q55.run (q101.run q204)))) _
          (q102 q204) (q103 q204) :); (Transfer.doneBase q101.stage _ (Transfer.finish _ _ q203 q206) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101.stage Type ℕ) q208 :) :);
          (Transfer.dischargeProof _ _ _ h _ q100 q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type ℕ) q211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type ℝ) q213 :) :);
          (Transfer.discharge _ _ (Page I) _ _ q54 q215 :) :); (Transfer.discharge _ _ (Rays c I) _ _ q48 q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33.stage (Type 1) Type) q217 :) :);
          (Transfer.dischargeProof _ _ _ cap _ q32 q219 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q220 :) :); (Transfer.discharge _ _ (Deck (Clock.q c) (fixed ℕ)) _ _ q8 q222 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q224 :)
        exact Transfer.doneClose _ _ q226); clear I B raw W pose n b cap x hx h; intro capture b n cap I W x B capture h capture)
    push_cast
    rw [mul_assoc,mul_assoc _ B]

    apply sum_uniform; intro i
    refine mul_le_mul ?_ (h i) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by positivity)

  · intro x hx
    have h := fun i => (pose i).right hx
    (suffices q0 : ∀ (capture : ℕ), ∀ (x15 : Fin capture → ℕ), ∀ (x16 : ℕ), (∀ (i : Fin capture), @LE.le ℕ _ (x15 i) (@HAdd.hAdd ℕ ℕ ℕ _ x16 (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) → ∀ {I : Type} {W : Fin capture → ((I → ℝ) → ℕ) × ((I → ℝ) → ℕ)} {x : I → ℝ} {B : ℝ} (capture_1 : ℕ), (∀ (i : Fin capture), Nat.cast ((W i).2 x) ≤ B * Nat.cast capture_1) → ∀ (capture_2 : ℕ), Nat.cast
       ((fun x => ∑ i, capture_2 * x15 i * (W i).1 x, fun x => ∑ i, capture_2 * x15 i * (W i).2 x).2 x) ≤ Nat.cast capture * (Nat.cast capture_2 * (Nat.cast x16 + 1) * B) * Nat.cast capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q92 := @instMulHy._proof_1 ℝ Real.instMul B (hnatCast (Clock.M c))
        have q94 := @hnatCast._proof_1 ℝ Real.instNatCast (Clock.M c)
        have q105 := @hnatCast._proof_1 ℝ Real.instNatCast (ieval (isnd (overlay W b)) x)
        have q106 := @ieval._proof_1 (Page I) (fixed ℕ) (isnd (overlay W b)) x
        have q164 := fun (q113 : ShelfModel.Stage) => have q162 := (fun (q114 : ShelfModel.Sample → ℕ) (q115 : Rep q113 (Clock.S c) q114) => have q160 := (fun (q116 : ShelfModel.Sample → ℕ) (q117 : Rep q113 (Clock.q c) q116) =>
          have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q116 (@Transfer.Prog.models_empty q113) q117 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q118 :);
          have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q116 i)) (@Transfer.Prog.models_empty q113) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q120 (@Transfer.tr_std q113 Type ℕ) :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q121 :); have q158 := (fun (q123 : Reidx q113)
          (q124 : (i : ShelfModel.Sample) → Fin (q116 (q123.run i)) → ℕ) (q125 : Rep q123.stage b q124) => have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q116
          (q123.run i))) (@Transfer.Prog.models_empty q123.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q123.stage)
          (@Rep.reidx q113 _ _ _ q116 q117 q123))) :); have q156 := (fun (q126 : ShelfModel.Sample → Type) (q127 : Rep q123.stage I q126) => have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q126
          (@Transfer.Prog.models_empty q123.stage) q127 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q129 (@Transfer.tr_std q123.stage Type ℝ) :);
          have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q126 i → ℝ)
          (@Transfer.Prog.models_empty q123.stage) q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q132 (@Transfer.tr_std q123.stage Type ℕ) :);
          have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q126 i → ℝ) → ℕ)
          (@Transfer.Prog.models_empty q123.stage) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q126 i → ℝ) → ℕ) q135 q134 :);
          have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Ray I) _ (fun i =>
          ((q126 i → ℝ) → ℕ) × ((q126 i → ℝ) → ℕ)) q128 q137 :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q138 :); have q155 := (fun (q140 : Reidx q123.stage) (q141 : (i : ShelfModel.Sample) → Fin (q116
          (q123.run (q140.run i))) → ((q126 (q140.run i) → ℝ) → ℕ) × ((q126 (q140.run i) → ℝ) → ℕ)) (q142 : Rep q140.stage W q141) => have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q126
          (q140.run i)) (@Transfer.Prog.models_empty q140.stage) (Rep.reidx q127 q140) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q116 (q123.run (q140.run i))) q143 (Rep.reidx
          (Rep.reidx q117 q123) q140) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ (fun i => q114 (q123.run (q140.run i))) q144 (Rep.reidx (Rep.reidx q115 q123) q140) :);
          have q146 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℕ) (Deck (Clock.q c) (fixed ℕ)) _ b _ (fun i => q124 (q140.run i)) q145 (Rep.reidx q125 q140) :); have q147 := (Transfer.Prog.models_push _ (fun ρ =>
          Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) _ W _ q141 q146 q142 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q126 (q140.run i) → ℝ)
          (@Transfer.Prog.models_empty q140.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q143 (@Transfer.tr_std _ Type ℝ))) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q148 (@Transfer.tr_std q140.stage Type ℕ) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q126 (q140.run i) → ℝ) → ℕ) (@Transfer.Prog.models_empty q140.stage) q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (Meter I) _ (fun i => (q126 (q140.run i) → ℝ) → ℕ) q151 q150 :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q152 :); have q154 := (@Transfer.Prog.fits q140.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
          ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
          Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (Deck (Clock.q c) (fixed ℕ)) (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I)
          (Clock.q c)) (Clock.S c)) b) W) (Ray I) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q126 (q140.run i)⟩, q116 (q123.run (q140.run i))⟩, q114 (q123.run (q140.run i))⟩, q124 (q140.run i)⟩, q141 i⟩) q147 q153 :);
          (Transfer.doneBase q140.stage _ q154 :) :); (Transfer.discharge _ _ (Rays c I) _ _ q139 q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q123.stage (Type 1) Type) q156 :) :); (Transfer.discharge _ _ (Deck
          (Clock.q c) (fixed ℕ)) _ _ q122 q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type ℕ) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type ℕ) q162 :)
        have q180 := @instMulHy._proof_1 ℝ Real.instMul (bigger c n B) (hnatCast (Clock.M c))
        have q181 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (Clock.q c)) (hnatCast (Clock.S c) * (hnatCast n + 1) * B)
        have q182 := @hnatCast._proof_1 ℝ Real.instNatCast (Clock.q c)
        have q185 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (Clock.S c) * (hnatCast n + 1)) B
        have q186 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (Clock.S c)) (hnatCast n + 1)
        have q187 := @hnatCast._proof_1 ℝ Real.instNatCast (Clock.S c)
        have q190 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast n) 1
        have q226 := fun (q1 : ShelfModel.Stage) => have q224 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.q c) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin
          (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q6 (@Transfer.tr_std q1 Type ℕ) :);
          have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q222 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q2 (q9.run i)) → ℕ) (q11 : Rep q9.stage b q10) => have q220 := (fun
          (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage n q12) => have q31 := (fun (q14 : NSA.Obj.El (HFin (Clock.q c))) (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q15.run i))))
          (q17 : Rep q15.stage q14 q16) => have q18 := (@ieval._proof_1 (HFin (Clock.q c)) (fixed ℕ) b q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q9.run (q15.run i)))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q9) q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (fixed ℕ) _ (fun i => ℕ) q21 (@Transfer.tr_std q15.stage Type ℕ) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin (Clock.q c)) (fixed ℕ)) _ b _ (fun i => q10 (q15.run i)) q22 (Rep.reidx q11 q15) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin (Clock.q c)) _ q14 _ q16 q23 q17 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval b q14) _ (fun i => q10 (q15.run i) (q16 i))
          (@Transfer.Prog.models_empty q15.stage) (Transfer.Prog.rep_read _ _ _ _ _ q18 _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx q13 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q26 (@Transfer.tr_std q15.stage ℕ 1) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat n 1) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q12 (q15.run i) + 1) q25 q28 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q29 :) :); have q32 := (@Transfer.tr_all q9.stage (HFin (Clock.q c)) (fun i => Fin (q2 (q9.run i))) (fun i => ieval b i ≤ n + 1) (fun i i_1 => q10 i i_1 ≤ q12 i + 1) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q9))) q31 :); have q219 := (fun (q33 : Reidx q9.stage) (q34 : ∀ (i : ShelfModel.Sample) (i_1 : Fin (q2 (q9.run
          (q33.run i)))), q10 (q33.run i) i_1 ≤ q12 (q33.run i) + 1) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q9.run (q33.run i))))
          (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q9) q33))) :);
          have q217 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q33.stage I q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q35 (@Transfer.Prog.models_empty q33.stage) q36 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q38 (@Transfer.tr_std q33.stage Type ℝ) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q35 i → ℝ) (@Transfer.Prog.models_empty q33.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q33.stage Type ℕ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q35 i → ℝ) → ℕ) (@Transfer.Prog.models_empty q33.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i =>
          (q35 i → ℝ) → ℕ) q44 q43 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Ray I) _ (fun i =>
          ((q35 i → ℝ) → ℕ) × ((q35 i → ℝ) → ℕ)) q37 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q216 := (fun (q49 : Reidx q33.stage) (q50 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q33.run
          (q49.run i)))) → ((q35 (q49.run i) → ℝ) → ℕ) × ((q35 (q49.run i) → ℝ) → ℕ)) (q51 : Rep q49.stage W q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q35 (q49.run i))
          (@Transfer.Prog.models_empty q49.stage) (Rep.reidx q36 q49) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q52 (@Transfer.tr_std q49.stage Type ℝ) :);
          have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q215 := (fun (q55 : Reidx q49.stage) (q56 : (i : ShelfModel.Sample) → q35 (q49.run (q55.run i)) → ℝ) (q57 : Rep q55.stage x q56) =>
          have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q33) q49) q55 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q9.run (q33.run (q49.run (q55.run i)))))
          (@Transfer.Prog.models_empty q55.stage) q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q63 :); have q191 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q33) q49) q55 :); have q213 := (fun
          (q58 : ShelfModel.Sample → ℝ) (q59 : Rep q55.stage B q58) => have q211 := (fun (q60 : ShelfModel.Sample → ℕ) (q61 : Rep q55.stage (Clock.M c) q60) => have q99 := (fun (q65 : NSA.Obj.El (HFin (Clock.q c))) (q66 : Reidx q55.stage)
          (q67 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q33.run (q49.run (q55.run (q66.run i))))))) (q68 : Rep q66.stage q65 q67) => have q69 := (@hnatCast._proof_1 ℝ Real.instNatCast (ieval (isnd (ieval W q65)) x) :);
          have q70 := (@ieval._proof_1 (Page I) (fixed ℕ) (isnd (ieval W q65)) x :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q36 q49) q55) q66 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
          (fun i => q35 (q49.run (q55.run (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q72
          (@Transfer.tr_std q66.stage Type ℝ) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q35
          (q49.run (q55.run (q66.run i))) → ℝ) (@Transfer.Prog.models_empty q66.stage) q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q75
          (@Transfer.tr_std q66.stage Type ℕ) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q9.run (q33.run (q49.run (q55.run (q66.run i)))))))
          (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ _ _ _ _ q62 q66))) :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ) (@Transfer.Prog.models_empty q66.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ q76) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _
          (fun i => (q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ) q78 q79 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
          (Ray I) _ (fun i => ((q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ) × ((q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ)) q77 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin (Clock.q c))
          (Ray I)) _ W _ (fun i => q50 (q55.run (q66.run i))) q82 (@Rep.reidx _ _ _ W _ (@Rep.reidx _ _ _ W q50 q51 q55) q66) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin (Clock.q c)) _ q65 _ q67 q83 q68 :);
          have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin (Clock.q c)) (Ray I) W q65) _ q84 :); have q86 := (@Transfer.Prog.models_push q66.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj
          (Meter I) (Meter I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Meter I)) (Meter I))
          (ieval W q65) (fun i => ⟨⟨PUnit.unit, (q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ⟩, (q35 (q49.run (q55.run (q66.run i))) → ℝ) → ℕ⟩) (fun i => q50 (q55.run (q66.run i)) (q67 i)) q80 q85 :);
          have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (Meter I) (Meter I) (ieval W q65)) _ q86 :); have q88 := (@Transfer.Prog.models_push q66.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
          (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Page I)) (fixed ℕ)) (isnd
          (ieval W q65)) (fun i => ⟨⟨PUnit.unit, q35 (q49.run (q55.run (q66.run i))) → ℝ⟩, ℕ⟩) (fun i => (q50 (q55.run (q66.run i)) (q67 i)).2) q76 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ (fun i =>
          q56 (q66.run i)) q88 (Rep.reidx q57 q66) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (isnd (ieval W q65)) x) _ (fun i => (q50 (q55.run (q66.run i)) (q67 i)).2 (q56 (q66.run i)))
          (@Transfer.Prog.models_empty q66.stage) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q89) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (ieval (isnd (ieval W q65)) x)) _ (fun i => Nat.cast ((q50
          (q55.run (q66.run i)) (q67 i)).2 (q56 (q66.run i)))) (@Transfer.Prog.models_empty q66.stage) (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q90) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ B _ (fun i => q58
          (q66.run i)) (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q59 q66) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q60 (q66.run i)) (@Transfer.Prog.models_empty q66.stage)
          (Rep.reidx q61 q66) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.M c)) _ (fun i => Nat.cast (q60 (q66.run i))) q93 (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q95) :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (B * hnatCast (Clock.M c)) _ (fun i => q58 (q66.run i) * Nat.cast (q60 (q66.run i))) q91 (Transfer.Prog.rep_read _ _ _ _ _ q92 _ q96) :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q97 :) :); have q100 := (@Transfer.tr_all q55.stage (HFin (Clock.q c)) (fun i => Fin (q2 (q9.run (q33.run (q49.run (q55.run i)))))) (fun i => hnatCast (ieval (isnd
          (ieval W i)) x) ≤ B * hnatCast (Clock.M c)) (fun i i_1 => Nat.cast ((q50 (q55.run i) i_1).2 (q56 i)) ≤ q58 i * Nat.cast (q60 i)) q64 q99 :); have q210 := (fun (q101 : Reidx q55.stage) (q102 : ∀ (i : ShelfModel.Sample) (i_1 : Fin
          (q2 (q9.run (q33.run (q49.run (q55.run (q101.run i))))))), Nat.cast ((q50 (q55.run (q101.run i)) i_1).2 (q56 (q101.run i))) ≤ q58 (q101.run i) * Nat.cast (q60 (q101.run i))) => have q107 := (Rep.reidx (Rep.reidx
          (Rep.reidx q36 q49) q55) q101 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q35 (q49.run (q55.run (q101.run i)))) (@Transfer.Prog.models_empty q101.stage) q107 :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q108 (@Transfer.tr_std q101.stage Type ℝ) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Page I) _ (fun i => q35 (q49.run (q55.run (q101.run i))) → ℝ) (@Transfer.Prog.models_empty q101.stage) q110 :);
          have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q111 (@Transfer.tr_std q101.stage Type ℕ) :); have q165 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
          (@Rep.reidx _ _ _ b q10 q11 q33) q49) q55) q101 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q9.run (q33.run (q49.run (q55.run (q101.run i)))))) q108
          (@Rep.reidx _ _ _ _ _ q62 q101) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q35 (q49.run (q55.run (q101.run i))) → ℝ) → ℕ)
          (@Transfer.Prog.models_empty q101.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q112) :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q112 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ (Meter I) _ (fun i => (q35 (q49.run (q55.run (q101.run i))) → ℝ) → ℕ) q171 q172 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _ q182 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q101.stage) (@Rep.reidx _ _ _ _ _ q62 q101)) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.q c)) _ (fun i => Nat.cast (q2 (q9.run (q33.run (q49.run (q55.run
          (q101.run i))))))) (@Transfer.Prog.models_empty q101.stage) q183 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q33.run (q49.run (q55.run (q101.run i)))))
          (@Transfer.Prog.models_empty q101.stage) (Rep.reidx q191 q101) :); have q193 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q12 (q33.run (q49.run (q55.run (q101.run i)))))) (@Transfer.Prog.models_empty q101.stage) q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i =>
          1) q194 (@Transfer.tr_std q101.stage ℝ 1) :); have q208 := (fun (q103 : ShelfModel.Sample → ℕ) (q104 : Rep q101.stage (Clock.S c) q103) => have q167 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Clock.S c) _ q103 q166 q104 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℕ) (Deck (Clock.q c) (fixed ℕ)) _ b _ (fun i => q10 (q33.run (q49.run (q55.run (q101.run i))))) q167 q165 :);
          have q169 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) _ W _ (fun i => q50 (q55.run (q101.run i))) q168 (@Rep.reidx _ _ _ W _
          (@Rep.reidx _ _ _ W q50 q51 q55) q101) :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q164) _ q169 :); have q174 := (@Transfer.Prog.models_push q101.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 × ρ.2) (ProdObj (Meter I) (Meter I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
          (Meter I)) (Meter I)) (overlay W b) (fun i => ⟨⟨PUnit.unit, (q35 (q49.run (q55.run (q101.run i))) → ℝ) → ℕ⟩, (q35 (q49.run (q55.run (q101.run i))) → ℝ) → ℕ⟩) (fun i => (fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run
          (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).1 x, fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).2 x)) q173 q170 :);
          have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (Meter I) (Meter I) (overlay W b)) _ q174 :); have q176 := (@Transfer.Prog.models_push q101.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
          (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Page I)) (fixed ℕ)) (isnd
          (overlay W b)) (fun i => ⟨⟨PUnit.unit, q35 (q49.run (q55.run (q101.run i))) → ℝ⟩, ℕ⟩) (fun i => (fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).1 x, fun x =>
          ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).2 x).2) q112 q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ (fun i => q56
          (q101.run i)) q176 (Rep.reidx q57 q101) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (isnd (overlay W b)) x) _ (fun i => (fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run
          (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).1 x, fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).2 x).2 (q56 (q101.run i)))
          (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q177) :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (ieval (isnd (overlay W b)) x)) _ (fun i => Nat.cast
          ((fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run (q101.run i)) i_1).1 x, fun x => ∑ i_1, q103 i * q10 (q33.run (q49.run (q55.run (q101.run i)))) i_1 * (q50 (q55.run
          (q101.run i)) i_1).2 x).2 (q56 (q101.run i)))) (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q105 _ q178) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ q103
          (@Transfer.Prog.models_empty q101.stage) q104 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.S c)) _ (fun i => Nat.cast (q103 i)) (@Transfer.Prog.models_empty q101.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q187 _ q188) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n + 1) _ (fun i => Nat.cast (q12 (q33.run (q49.run (q55.run (q101.run i))))) + 1) q189
          (Transfer.Prog.rep_read _ _ _ _ _ q190 _ q195) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.S c) * (hnatCast n + 1)) _ (fun i => Nat.cast (q103 i) * (Nat.cast (q12 (q33.run (q49.run
          (q55.run (q101.run i))))) + 1)) (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q186 _ q196) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ B _ (fun i => q58 (q101.run i)) q197
          (Rep.reidx q59 q101) :); have q199 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.S c) * (hnatCast n + 1) * B) _ (fun i => Nat.cast (q103 i) * (Nat.cast (q12 (q33.run (q49.run (q55.run
          (q101.run i))))) + 1) * q58 (q101.run i)) q184 (Transfer.Prog.rep_read _ _ _ _ _ q185 _ q198) :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (bigger c n B) _ (fun i => Nat.cast (q2 (q9.run (q33.run (q49.run
          (q55.run (q101.run i)))))) * (Nat.cast (q103 i) * (Nat.cast (q12 (q33.run (q49.run (q55.run (q101.run i))))) + 1) * q58 (q101.run i))) (@Transfer.Prog.models_empty q101.stage) (Transfer.Prog.rep_read _ _ _ _ _ q181 _ q199) :);
          have q201 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (Clock.M c)) _ (fun i => Nat.cast (q60 (q101.run i))) q200 (@Transfer.Prog.rep_read _ _ _ _ _ _ q94 _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q101.stage) (@Rep.reidx _ _ _ _ q60 q61 q101))) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (bigger c n B * hnatCast (Clock.M c)) _ (fun i => Nat.cast
          (q2 (q9.run (q33.run (q49.run (q55.run (q101.run i)))))) * (Nat.cast (q103 i) * (Nat.cast (q12 (q33.run (q49.run (q55.run (q101.run i))))) + 1) * q58 (q101.run i)) * Nat.cast (q60 (q101.run i))) q179
          (Transfer.Prog.rep_read _ _ _ _ _ q180 _ q201) :); have q203 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q202 :); have q206 := (fun (q204 : ShelfModel.Sample) => q0 _ _ _ (q34 (q49.run (q55.run (q101.run q204)))) _
          (q102 q204) (q103 q204) :); (Transfer.doneBase q101.stage _ (Transfer.finish _ _ q203 q206) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101.stage Type ℕ) q208 :) :);
          (Transfer.dischargeProof _ _ _ h _ q100 q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type ℕ) q211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type ℝ) q213 :) :);
          (Transfer.discharge _ _ (Page I) _ _ q54 q215 :) :); (Transfer.discharge _ _ (Rays c I) _ _ q48 q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33.stage (Type 1) Type) q217 :) :);
          (Transfer.dischargeProof _ _ _ cap _ q32 q219 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q220 :) :); (Transfer.discharge _ _ (Deck (Clock.q c) (fixed ℕ)) _ _ q8 q222 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q224 :)
        exact Transfer.doneClose _ _ q226); clear I B raw W pose n b cap x hx h; intro capture b n cap I W x B capture h capture)
    push_cast
    rw [mul_assoc,mul_assoc _ B]
    apply sum_uniform; intro i
    refine mul_le_mul ?_ (h i) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by positivity)
  · intro x y z hx hy hz e
    have h := fun i => (pose i).law hx hy hz e
    (suffices q0 : ∀ (capture : ℕ), ∀ (x20 : Fin capture → ℕ), ∀ (x21 : ℕ), (∀ (i : Fin capture), @LE.le ℕ _ (x20 i) (@HAdd.hAdd ℕ ℕ ℕ _ x21 (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) → ∀ {x23 : Type}, ∀ {x24 : Fin capture → ((x23 → ℝ) → ℕ) × ((x23 → ℝ) → ℕ)}, ∀ {x25 : x23 → ℝ}, ∀ {x26 : x23 → ℝ}, ∀ {x27 : x23 → ℝ}, ∀ {x28 : ℝ}, (∀ (i : Fin capture), @LE.le ℝ _
       (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast (R := ℝ) ((x24 i).1 x25) - (Nat.cast (R := ℝ) ((x24 i).2 x26) + Nat.cast (R := ℝ) ((x24 i).2 x27)))) x28) → ∀ (x30 : ℕ), @LE.le ℝ _
       (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (Nat.cast (R := ℝ) ((fun x => ∑ i, x30 * x20 i * (x24 i).1 x, fun x => ∑ i, x30 * x20 i * (x24 i).2 x).1 x25) - (Nat.cast (R := ℝ) ((fun x =>
       ∑ i, x30 * x20 i * (x24 i).1 x, fun x => ∑ i, x30 * x20 i * (x24 i).2 x).2 x26) + Nat.cast (R := ℝ) ((fun x => ∑ i, x30 * x20 i * (x24 i).1 x, fun x => ∑ i, x30 * x20 i * (x24 i).2 x).2 x27)))) (Nat.cast (R := ℝ) capture * (Nat.cast
       (R := ℝ) x30 * (Nat.cast (R := ℝ) x21 + 1) * x28)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q5 := HFin (Clock.q c)
        let q14 := Deck (Clock.q c) (fixed ℕ)
        let q42 := fixed ℝ
        let q119 := Arr (Page I) (fixed ℕ)
        let q155 := overlay W b
        let q156 := ieval (ifst q155) x
        let q157 := hnatCast (α := ℝ) q156
        let q158 := isnd q155
        let q159 := ieval q158 z
        let q160 := hnatCast (α := ℝ) q159
        let q161 := ieval q158 y
        let q162 := hnatCast (α := ℝ) q161
        let q163 := q160 + q162
        let q164 := q157 - q163
        have q169 := fun (q152 : ShelfModel.Stage) => have q167 := (fun (q153 : ShelfModel.Sample → ℝ) (q154 : Rep q152 q164 q153) => have q165 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q164 _ q153
          (@Transfer.Prog.models_empty q152) q154 :); have q166 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q42 _ q165 (@Transfer.tr_std q152 Type ℝ) :); (Transfer.doneBase q152 _ q166 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q152 Type ℝ) q167 :)
        have q225 := fun (q175 : ShelfModel.Stage) => have q223 := (fun (q176 : ShelfModel.Sample → ℕ) (q177 : Rep q175 (Clock.S c) q176) => have q221 := (fun (q178 : ShelfModel.Sample → ℕ) (q179 : Rep q175 (Clock.q c) q178) =>
          have q180 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q178 (@Transfer.Prog.models_empty q175) q179 :); have q181 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q180 :);
          have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q178 i)) (@Transfer.Prog.models_empty q175) q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q182
          (@Transfer.tr_std q175 Type ℕ) :); have q184 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q183 :); have q220 := (fun (q185 : Reidx q175) (q186 : (i : ShelfModel.Sample) → Fin (q178 (q185.run i)) → ℕ)
          (q187 : Rep q185.stage b q186) => have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q178 (q185.run i))) (@Transfer.Prog.models_empty q185.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q185.stage) (@Rep.reidx q175 _ _ _ q178 q179 q185))) :); have q218 := (fun (q188 : ShelfModel.Sample → Type) (q189 : Rep q185.stage I q188) =>
          have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q188 (@Transfer.Prog.models_empty q185.stage) q189 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => ℝ) q191
          (@Transfer.tr_std q185.stage Type ℝ) :); have q193 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q188 i → ℝ)
          (@Transfer.Prog.models_empty q185.stage) q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q194 (@Transfer.tr_std q185.stage Type ℕ) :); have q196 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.1.2 → ρ.2) _ _ q195 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q188 i → ℝ) → ℕ) (@Transfer.Prog.models_empty q185.stage) q196 :); have q198 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q188 i → ℝ) → ℕ) q197 q196 :); have q199 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _
          (fun i => ((q188 i → ℝ) → ℕ) × ((q188 i → ℝ) → ℕ)) q190 q199 :); have q201 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q200 :); have q217 := (fun (q202 : Reidx q185.stage) (q203 : (i : ShelfModel.Sample) → Fin
          (q178 (q185.run (q202.run i))) → ((q188 (q202.run i) → ℝ) → ℕ) × ((q188 (q202.run i) → ℝ) → ℕ)) (q204 : Rep q202.stage W q203) => have q205 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q188 (q202.run i))
          (@Transfer.Prog.models_empty q202.stage) (Rep.reidx q189 q202) :); have q206 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q178 (q185.run (q202.run i))) q205 (Rep.reidx
          (Rep.reidx q179 q185) q202) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ (fun i => q176 (q185.run (q202.run i))) q206 (Rep.reidx (Rep.reidx q177 q185) q202) :);
          have q208 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℕ) q14 _ b _ (fun i => q186 (q202.run i)) q207 (Rep.reidx q187 q202) :); have q209 := (Transfer.Prog.models_push _ (fun ρ =>
          Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) _ W _ q203 q208 q204 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q188 (q202.run i) → ℝ)
          (@Transfer.Prog.models_empty q202.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q42 _ _ q205 (@Transfer.tr_std _ Type ℝ))) :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
          (fixed ℕ) _ (fun i => ℕ) q210 (@Transfer.tr_std q202.stage Type ℕ) :); have q212 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _
          (fun i => (q188 (q202.run i) → ℝ) → ℕ) (@Transfer.Prog.models_empty q202.stage) q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q188 (q202.run i) → ℝ) → ℕ) q213 q212 :);
          have q215 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q214 :); have q216 := (@Transfer.Prog.fits q202.stage
          ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
          ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
          Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) q14 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
          ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) b) W) (Ray I) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q188
          (q202.run i)⟩, q178 (q185.run (q202.run i))⟩, q176 (q185.run (q202.run i))⟩, q186 (q202.run i)⟩, q203 i⟩) q209 q215 :); (Transfer.doneBase q202.stage _ q216 :) :); (Transfer.discharge _ _ (Rays c I) _ _ q201 q217 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q185.stage (Type 1) Type) q218 :) :); (Transfer.discharge _ _ q14 _ _ q184 q220 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175 Type ℕ) q221 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175 Type ℕ) q223 :)
        let q262 := hnatCast (α := ℝ) n + 1
        let q263 := hnatCast (α := ℝ) (Clock.S c) * q262
        let q264 := q263 * B
        have q265 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (α := ℝ) (Clock.q c)) q264
        have q266 := @hnatCast._proof_1 ℝ Real.instNatCast (Clock.q c)
        have q269 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (α := ℝ) (Clock.S c)) q262
        have q270 := @hnatCast._proof_1 ℝ Real.instNatCast (Clock.S c)
        have q273 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (α := ℝ) n) 1
        have q308 := fun (q1 : ShelfModel.Stage) => have q306 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.q c) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 i))
          (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q8 (@Transfer.tr_std q1 Type ℕ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q9 :); have q305 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Fin (q2 (q11.run i)) → ℕ) (q13 : Rep q11.stage b q12) => have q303 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q11.stage n q15) =>
          have q34 := (fun (q17 : NSA.Obj.El q5) (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q18.run i)))) (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
          (Clock.q c) _ (fun i => q2 (q11.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q11) q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q11.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _
          (fun i => ℕ) q23 (@Transfer.tr_std q18.stage Type ℕ) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q5 (fixed ℕ)) _ b _ (fun i => q12 (q18.run i)) q24 (Rep.reidx q13 q18) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q5 _ q17 _ q19 q25 q20 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q5 (fixed ℕ) b q17) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (ieval b q17) _ (fun i => q12 (q18.run i) (q19 i)) (@Transfer.Prog.models_empty q18.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q15 (q18.run i))
          (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q16 q18) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q29 (@Transfer.tr_std q18.stage ℕ 1) :);
          have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q15 (q18.run i) + 1) q28 q31 :);
          (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :) :); have q35 := (@Transfer.tr_all q11.stage q5 (fun i => Fin (q2 (q11.run i))) (fun i => ieval b i ≤ n + 1) (fun i i_1 => q12 i i_1 ≤ q15 i + 1)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q11))) q34 :); have q302 := (fun (q36 : Reidx q11.stage)
          (q37 : ∀ (i : ShelfModel.Sample) (i_1 : Fin (q2 (q11.run (q36.run i)))), q12 (q36.run i) i_1 ≤ q15 (q36.run i) + 1) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q11.run (q36.run i))))
          (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q11) q36))) :);
          have q300 := (fun (q38 : ShelfModel.Sample → Type) (q39 : Rep q36.stage I q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q38 (@Transfer.Prog.models_empty q36.stage) q39 :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => ℝ) q41 (@Transfer.tr_std q36.stage Type ℝ) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q38 i → ℝ) (@Transfer.Prog.models_empty q36.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i =>
          ℕ) q45 (@Transfer.tr_std q36.stage Type ℕ) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q38 i → ℝ) → ℕ)
          (@Transfer.Prog.models_empty q36.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q38 i → ℝ) → ℕ) q48 q47 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _ (fun i => ((q38 i → ℝ) → ℕ) × ((q38 i → ℝ) → ℕ)) q40 q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q51 :); have q299 := (fun (q53 : Reidx q36.stage) (q54 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q36.run (q53.run i)))) → ((q38 (q53.run i) → ℝ) → ℕ) × ((q38 (q53.run i) → ℝ) → ℕ))
          (q55 : Rep q53.stage W q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q38 (q53.run i)) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q39 q53) :); have q57 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q42 _ (fun i => ℝ) q56 (@Transfer.tr_std q53.stage Type ℝ) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q298 := (fun (q59 : Reidx q53.stage)
          (q60 : (i : ShelfModel.Sample) → q38 (q53.run (q59.run i)) → ℝ) (q61 : Rep q59.stage x q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q38 (q53.run (q59.run i)))
          (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx q39 q53) q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => ℝ) q62 (@Transfer.tr_std q59.stage Type ℝ) :);
          have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q77 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q11) q36) q53) q59 :); have q274 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q36) q53) q59 :);
          have q297 := (fun (q65 : Reidx q59.stage) (q66 : (i : ShelfModel.Sample) → q38 (q53.run (q59.run (q65.run i))) → ℝ) (q67 : Rep q65.stage z q66) => have q68 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q53) q59) q65 :);
          have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q38 (q53.run (q59.run (q65.run i)))) (@Transfer.Prog.models_empty q65.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _
          (fun i => ℝ) q69 (@Transfer.tr_std q65.stage Type ℝ) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q226 := (Rep.reidx (@Rep.reidx _ q14 _ b _ (@Rep.reidx _ q14 _ b _
          (@Rep.reidx _ q14 _ b q12 q13 q36) q53) q59) q65 :); have q296 := (fun (q72 : Reidx q65.stage) (q73 : (i : ShelfModel.Sample) → q38 (q53.run (q59.run (q65.run (q72.run i)))) → ℝ) (q74 : Rep q72.stage y q73) =>
          have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q11.run (q36.run (q53.run (q59.run (q65.run (q72.run i))))))) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx
          (Rep.reidx q77 q65) q72) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q78 :); have q294 := (fun (q75 : ShelfModel.Sample → ℝ) (q76 : Rep q72.stage B q75) =>
          have q146 : (∀ (q80 : NSA.Obj.El q5), ∀ (q81 : Reidx q72.stage), ∀ (q82 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q36.run (q53.run (q59.run (q65.run (q72.run
            (q81.run i))))))))), (Rep q81.stage q80 q82) → @Transfer.Tr q81.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q42 (Transfer.Prog.push Unit
            (fun ρ => ℝ) q42 Transfer.Prog.empty |hnatCast (α := ℝ) (ieval (ifst (ieval W q80)) x) - (hnatCast (α := ℝ) (ieval (isnd (ieval W q80)) z) + hnatCast (α := ℝ) (ieval (isnd (ieval W q80)) y))|) B)) (fun (i : ShelfModel.Sample) =>
            @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).1 (q60 (q65.run (q72.run (q81.run i))))) - (Nat.cast (R := ℝ)
            ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q66 (q72.run (q81.run i)))) + Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q73 (q81.run i))))|⟩, q75 (q81.run i)⟩))) (@Sigma.snd
            ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).1 (q60 (q65.run (q72.run (q81.run i))))) - (Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i))))
            (q82 i)).2 (q66 (q72.run (q81.run i)))) + Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q73 (q81.run i))))|⟩, q75 (q81.run i)⟩)))) := (fun (q80 : NSA.Obj.El q5) (q81 : Reidx q72.stage)
          (q82 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q36.run (q53.run (q59.run (q65.run (q72.run (q81.run i))))))))) (q83 : Rep q81.stage q80 q82) => let q87 := (ieval W q80 :); let q88 := (ieval (ifst q87) x :);
          let q89 := (hnatCast (α := ℝ) q88 :); let q90 := (isnd q87 :); let q91 := (ieval q90 z :); let q92 := (hnatCast (α := ℝ) q91 :); let q93 := (ieval q90 y :); let q94 := (hnatCast (α := ℝ) q93 :); let q95 := (q92 + q94 :);
          let q96 := (q89 - q95 :); have q101 := (fun (q84 : ShelfModel.Stage) => have q99 := (fun (q85 : ShelfModel.Sample → ℝ) (q86 : Rep q84 q96 q85) => have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q96 _ q85
          (@Transfer.Prog.models_empty q84) q86 :); have q98 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q42 _ q97 (@Transfer.tr_std q84 Type ℝ) :); (Transfer.doneBase q84 _ q98 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q84 Type ℝ) q99 :) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q38 (q53.run (q59.run (q65.run (q72.run (q81.run i)))))) (@Transfer.Prog.models_empty q81.stage)
          (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q68 q72) q81) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => ℝ) q102 (@Transfer.tr_std q81.stage Type ℝ) :);
          have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q38 (q53.run (q59.run (q65.run (q72.run (q81.run i))))) → ℝ)
          (@Transfer.Prog.models_empty q81.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q105 (@Transfer.tr_std q81.stage Type ℕ) :); have q107 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q5 _ (fun i => Fin (q2 (q11.run (q36.run (q53.run (q59.run (q65.run (q72.run (q81.run i))))))))) (@Transfer.Prog.models_empty q81.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q77 q65) q72) q81))) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q38
          (q53.run (q59.run (q65.run (q72.run (q81.run i))))) → ℝ) → ℕ) (@Transfer.Prog.models_empty q81.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q106) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q106 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q38 (q53.run (q59.run (q65.run (q72.run (q81.run i))))) → ℝ) → ℕ) q108 q109 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _ (fun i => ((q38 (q53.run (q59.run (q65.run (q72.run (q81.run i))))) → ℝ) → ℕ) × ((q38 (q53.run (q59.run (q65.run (q72.run
          (q81.run i))))) → ℝ) → ℕ)) q107 q111 :); have q113 := (Rep.reidx (@Rep.reidx _ _ _ W _ (@Rep.reidx _ _ _ W _ (@Rep.reidx _ _ _ W q54 q55 q59) q65) q72) q81 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
          (Arr q5 (Ray I)) _ W _ (fun i => q54 (q59.run (q65.run (q72.run (q81.run i))))) q112 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q5 _ q80 _ q82 q114 q83 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q5 (Ray I) W q80) _ q115 :); have q117 := (@Transfer.Prog.models_push q81.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj (Meter I) (Meter I)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Meter I)) (Meter I)) q87 (fun i => ⟨⟨PUnit.unit, (q38 (q53.run (q59.run (q65.run (q72.run
          (q81.run i))))) → ℝ) → ℕ⟩, (q38 (q53.run (q59.run (q65.run (q72.run (q81.run i))))) → ℝ) → ℕ⟩) (fun i => q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)) q110 q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ifst._proof_1 (Meter I) (Meter I) q87) _ q117 :); have q120 := (@Transfer.Prog.models_push q81.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q119 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
          Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) (ifst q87) (fun i => ⟨⟨PUnit.unit, q38 (q53.run (q59.run (q65.run (q72.run (q81.run i))))) → ℝ⟩, ℕ⟩) (fun i => (q54 (q59.run
          (q65.run (q72.run (q81.run i)))) (q82 i)).1) q106 q118 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ (fun i => q60 (q65.run (q72.run (q81.run i)))) q120 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x q60 q61 q65) q72) q81) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Page I) (fixed ℕ) (ifst q87) x) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q88 _
          (fun i => (q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).1 (q60 (q65.run (q72.run (q81.run i))))) (@Transfer.Prog.models_empty q81.stage) q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q88) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q89 _ (fun i => Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).1 (q60 (q65.run
          (q72.run (q81.run i)))))) (@Transfer.Prog.models_empty q81.stage) q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (Meter I) (Meter I) q87) _ q117 :); have q127 := (@Transfer.Prog.models_push q81.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q119 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) q90
          (fun i => ⟨⟨PUnit.unit, q38 (q53.run (q59.run (q65.run (q72.run (q81.run i))))) → ℝ⟩, ℕ⟩) (fun i => (q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2) q106 q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) (Page I) _ z _ (fun i => q66 (q72.run (q81.run i))) q127 (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q66 q67 q72) q81) :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Page I) (fixed ℕ) q90 z) _ q128 :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q91 _ (fun i => (q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q66 (q72.run (q81.run i)))) (@Transfer.Prog.models_empty q81.stage) q129 :);
          have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q91) _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q92 _ (fun i => Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run
          (q81.run i)))) (q82 i)).2 (q66 (q72.run (q81.run i))))) (@Transfer.Prog.models_empty q81.stage) q131 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Page I) (fixed ℕ) q90 y) _
          (@Transfer.Prog.models_push _ _ _ _ _ y _ _ q127 (@Rep.reidx _ _ _ y q73 q74 q81)) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q93 _ (fun i => (q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2
          (q73 (q81.run i))) (@Transfer.Prog.models_empty q81.stage) q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q93) _ q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q42 _ q94 _ (fun i => Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q73 (q81.run i)))) q132 q135 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q92 q94) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q95 _ (fun i => Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q66 (q72.run
          (q81.run i)))) + Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q73 (q81.run i)))) q125 q137 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q89 q95) _ q138 :);
          have q140 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q96 _ (fun i => Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).1 (q60 (q65.run (q72.run (q81.run i))))) - (Nat.cast (R := ℝ) ((q54 (q59.run
          (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q66 (q72.run (q81.run i)))) + Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q73 (q81.run i))))) (@Transfer.Prog.models_empty q81.stage) q139 :);
          have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ q140 :); have q142 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _
          (|q96|) _ (fun i => |Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).1 (q60 (q65.run (q72.run (q81.run i))))) - (Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q66 (q72.run
          (q81.run i)))) + Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q81.run i)))) (q82 i)).2 (q73 (q81.run i))))|) (@Transfer.Prog.models_empty q81.stage) q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ B _
          (fun i => q75 (q81.run i)) q143 (Rep.reidx q76 q81) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q144 :) :); have q147 := (Transfer.tr_all q5 _ (fun i => |hnatCast (α := ℝ) (ieval (ifst (ieval W i)) x) - (hnatCast
          (α := ℝ) (ieval (isnd (ieval W i)) z) + hnatCast (α := ℝ) (ieval (isnd (ieval W i)) y))| ≤ B) (fun i i_1 => |Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run i))) i_1).1 (q60 (q65.run (q72.run i)))) - (Nat.cast (R := ℝ) ((q54
          (q59.run (q65.run (q72.run i))) i_1).2 (q66 (q72.run i))) + Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run i))) i_1).2 (q73 i)))| ≤ q75 i) q79 q146 :); have q293 := (fun (q148 : Reidx q72.stage)
          (q149 : ∀ (i : ShelfModel.Sample) (i_1 : Fin (q2 (q11.run (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i))))))))), |Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 (q60 (q65.run (q72.run
          (q148.run i))))) - (Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 (q66 (q72.run (q148.run i)))) + Nat.cast (R := ℝ) ((q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 (q73 (q148.run i))))| ≤ q75
          (q148.run i)) => have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q38 (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) (@Transfer.Prog.models_empty q148.stage) (@Rep.reidx _ q4 _ I _
          (@Rep.reidx _ q4 _ I _ q68 q72) q148) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => ℝ) q170 (@Transfer.tr_std q148.stage Type ℝ) :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q38 (q53.run (q59.run (q65.run (q72.run (q148.run i))))) → ℝ) (@Transfer.Prog.models_empty q148.stage) q172 :);
          have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q173 (@Transfer.tr_std q148.stage Type ℕ) :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2
          (q11.run (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))))) q170 (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q77 q65) q72) q148) :); have q230 := (Rep.reidx (@Rep.reidx _ _ _ W _ (@Rep.reidx _ _ _ W _
          (@Rep.reidx _ _ _ W q54 q55 q59) q65) q72) q148 :); have q233 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q38 (q53.run (q59.run (q65.run (q72.run (q148.run i))))) → ℝ) → ℕ)
          (@Transfer.Prog.models_empty q148.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q174) :); have q234 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q174 :); have q235 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ (Meter I) _ (fun i => (q38 (q53.run (q59.run (q65.run (q72.run (q148.run i))))) → ℝ) → ℕ) q233 q234 :); have q267 := (Transfer.Prog.rep_read _ _ _ _ _ q266 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty q148.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q77 q65) q72) q148)) :); have q268 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ (hnatCast (α := ℝ) (Clock.q c)) _ (fun i => Nat.cast
          (R := ℝ) (q2 (q11.run (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i))))))))) (@Transfer.Prog.models_empty q148.stage) q267 :); have q275 := (Rep.reidx (Rep.reidx (Rep.reidx q274 q65) q72) q148 :);
          have q276 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q15 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i))))))) (@Transfer.Prog.models_empty q148.stage) q275 :);
          have q277 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q276 :); have q278 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ (hnatCast (α := ℝ) n) _ (fun i => Nat.cast (R := ℝ) (q15 (q36.run
          (q53.run (q59.run (q65.run (q72.run (q148.run i)))))))) (@Transfer.Prog.models_empty q148.stage) q277 :); have q279 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ 1 _ (fun i => 1) q278 (@Transfer.tr_std q148.stage ℝ 1) :);
          have q291 := (fun (q150 : ShelfModel.Sample → ℕ) (q151 : Rep q148.stage (Clock.S c) q150) => have q228 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ q150 q227 q151 :);
          have q229 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℕ) q14 _ b _ (fun i => q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i))))))) q228 (Rep.reidx (Rep.reidx q226 q72) q148) :);
          have q231 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) (Rays c I) _ W _ (fun i => q54 (q59.run (q65.run (q72.run (q148.run i))))) q229 q230 :);
          have q232 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q225) _ q231 :); have q236 := (@Transfer.Prog.models_push q148.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj (Meter I) (Meter I))
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Meter I)) (Meter I)) q155 (fun i => ⟨⟨PUnit.unit, (q38 (q53.run (q59.run (q65.run (q72.run
          (q148.run i))))) → ℝ) → ℕ⟩, (q38 (q53.run (q59.run (q65.run (q72.run (q148.run i))))) → ℝ) → ℕ⟩) (fun i => (fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run
          (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x)) q235 q232 :);
          have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (Meter I) (Meter I) q155) _ q236 :); have q238 := (@Transfer.Prog.models_push q148.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q119
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) (ifst q155) (fun i => ⟨⟨PUnit.unit, q38 (q53.run (q59.run (q65.run (q72.run
          (q148.run i))))) → ℝ⟩, ℕ⟩) (fun i => (fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12
          (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).1) q174 q237 :); have q239 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ (fun i =>
          q60 (q65.run (q72.run (q148.run i)))) q238 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q60 q61 q65) q72) q148) :); have q240 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Page I) (fixed ℕ)
          (ifst q155) x) _ q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q156 _ (fun i => (fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run
          (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).1 (q60 (q65.run (q72.run
          (q148.run i))))) (@Transfer.Prog.models_empty q148.stage) q240 :); have q242 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q156) _ q241 :); have q243 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q42 _ q157 _ (fun i => Nat.cast (R := ℝ) ((fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12
          (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).1 (q60 (q65.run (q72.run (q148.run i)))))) (@Transfer.Prog.models_empty q148.stage) q242 :);
          have q244 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 (Meter I) (Meter I) q155) _ q236 :); have q245 := (@Transfer.Prog.models_push q148.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q119
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) q158 (fun i => ⟨⟨PUnit.unit, q38 (q53.run (q59.run (q65.run (q72.run
          (q148.run i))))) → ℝ⟩, ℕ⟩) (fun i => (fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12
          (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2) q174 q244 :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ z _ (fun i =>
          q66 (q72.run (q148.run i))) q245 (@Rep.reidx _ _ _ z _ (@Rep.reidx _ _ _ z q66 q67 q72) q148) :); have q247 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Page I) (fixed ℕ) q158 z) _ q246 :);
          have q248 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q159 _ (fun i => (fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run
          (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2 (q66 (q72.run (q148.run i))))
          (@Transfer.Prog.models_empty q148.stage) q247 :); have q249 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q159) _ q248 :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q160 _ (fun i =>
          Nat.cast (R := ℝ) ((fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run
          (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2 (q66 (q72.run (q148.run i))))) (@Transfer.Prog.models_empty q148.stage) q249 :);
          have q251 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Page I) (fixed ℕ) q158 y) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _ q245 (@Rep.reidx _ _ _ y q73 q74 q148)) :); have q252 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q161 _ (fun i => (fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12
          (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2 (q73 (q148.run i))) (@Transfer.Prog.models_empty q148.stage) q251 :);
          have q253 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q161) _ q252 :); have q254 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q162 _ (fun i => Nat.cast (R := ℝ) ((fun x => ∑ i_1, q150 i * q12
          (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54
          (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2 (q73 (q148.run i)))) q250 q253 :); have q255 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q160 q162) _ q254 :);
          have q256 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q163 _ (fun i => Nat.cast (R := ℝ) ((fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run
          (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2 (q66 (q72.run (q148.run i)))) + Nat.cast
          (R := ℝ) ((fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run
          (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2 (q73 (q148.run i)))) q243 q255 :); have q257 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instSubHy._proof_1 ℝ Real.instSub q157 q163) _ q256 :); have q258 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q164 _ (fun i => Nat.cast (R := ℝ) ((fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run
          (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run
          (q148.run i)))) i_1).2 x).1 (q60 (q65.run (q72.run (q148.run i))))) - (Nat.cast (R := ℝ) ((fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run
          (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2 (q66 (q72.run (q148.run i)))) + Nat.cast
          (R := ℝ) ((fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run
          (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2 (q73 (q148.run i))))) (@Transfer.Prog.models_empty q148.stage) q257 :); have q259 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q169) _ q258 :); have q260 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q259 :); have q261 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ (|q164|) _ (fun i => |Nat.cast (R := ℝ) ((fun x =>
          ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run
          (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).1 (q60 (q65.run (q72.run (q148.run i))))) - (Nat.cast (R := ℝ) ((fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run
          (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run
          (q148.run i)))) i_1).2 x).2 (q66 (q72.run (q148.run i)))) + Nat.cast (R := ℝ) ((fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run
          (q148.run i)))) i_1).1 x, fun x => ∑ i_1, q150 i * q12 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i)))))) i_1 * (q54 (q59.run (q65.run (q72.run (q148.run i)))) i_1).2 x).2 (q73 (q148.run i))))|)
          (@Transfer.Prog.models_empty q148.stage) q260 :); have q271 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ q150 (@Transfer.Prog.models_empty q148.stage) q151 :); have q272 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q42 _ (hnatCast (α := ℝ) (Clock.S c)) _ (fun i => Nat.cast (R := ℝ) (q150 i)) (@Transfer.Prog.models_empty q148.stage) (Transfer.Prog.rep_read _ _ _ _ _ q270 _ q271) :); have q280 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q42 _ q262 _ (fun i => Nat.cast (R := ℝ) (q15 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i))))))) + 1) q272 (Transfer.Prog.rep_read _ _ _ _ _ q273 _ q279) :); have q281 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q42 _ q263 _ (fun i => Nat.cast (R := ℝ) (q150 i) * (Nat.cast (R := ℝ) (q15 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i))))))) + 1)) (@Transfer.Prog.models_empty q148.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q269 _ q280) :); have q282 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ B _ (fun i => q75 (q148.run i)) q281 (Rep.reidx q76 q148) :); have q283 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMulHy._proof_1 ℝ Real.instMul q263 B) _ q282 :); have q284 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ q264 _ (fun i => Nat.cast (R := ℝ) (q150 i) * (Nat.cast (R := ℝ) (q15 (q36.run (q53.run (q59.run (q65.run (q72.run
          (q148.run i))))))) + 1) * q75 (q148.run i)) q268 q283 :); have q285 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q42 _ (bigger c n B) _ (fun i => Nat.cast (R := ℝ) (q2 (q11.run (q36.run (q53.run (q59.run (q65.run (q72.run
          (q148.run i)))))))) * (Nat.cast (R := ℝ) (q150 i) * (Nat.cast (R := ℝ) (q15 (q36.run (q53.run (q59.run (q65.run (q72.run (q148.run i))))))) + 1) * q75 (q148.run i))) q261 (Transfer.Prog.rep_read _ _ _ _ _ q265 _ q284) :);
          have q286 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q285 :); have q289 := (fun (q287 : ShelfModel.Sample) => have q288 := (q37 (q53.run (q59.run (q65.run (q72.run (q148.run q287))))) :); (q0 _ _ _ q288 (q149 q287)
          (q150 q287) :) :); (Transfer.doneBase q148.stage _ (Transfer.finish _ _ q286 q289) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148.stage Type ℕ) q291 :) :); (Transfer.dischargeProof _ _ _ h _ q147 q293 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72.stage Type ℝ) q294 :) :); (Transfer.discharge _ _ (Page I) _ _ q71 q296 :) :); (Transfer.discharge _ _ (Page I) _ _ q64 q297 :) :); (Transfer.discharge _ _
          (Page I) _ _ q58 q298 :) :); (Transfer.discharge _ _ (Rays c I) _ _ q52 q299 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage (Type 1) Type) q300 :) :); (Transfer.dischargeProof _ _ _ cap _ q35 q302 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type ℕ) q303 :) :); (Transfer.discharge _ _ q14 _ _ q10 q305 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q306 :)
        exact Transfer.doneClose _ _ q308); clear I B raw W pose n b cap x y z hx hy hz e h; intro capture b n cap I W x z y B h capture)
    push_cast
    rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply sum_uniform; intro i
    rw [←mul_add,←mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ _ * (b i:ℝ))]
    refine mul_le_mul ?_ (h i) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap i) (by positivity)

variable {n : ℕˢ}

def charge (b : Coeff c n) : Deck c.q (fixed ℕ) := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin (delta% (delta% ρ.1).2) → Fin (delta% ρ.2))) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2) → ℕ) (fun ρ i =>
  ((delta% ρ.2) i).val + 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → Fin (delta% ρ.2)) (Coeff c n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) b) (Deck (Clock.q c) (fixed ℕ)) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.q c) q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                          (fixed ℕ) _ (Clock.q c) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _
                                                          (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q24 := (fun (q4 : ShelfModel.Sample → ℕ)
                                                          (q5 : Rep q1 n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.rep_readType _
                                                          (fun ρ => Fin ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q4 i)) q8 q10 :);
                                                          have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q23 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → Fin (q2 (q13.run i)) → Fin (q4
                                                          (q13.run i))) (q15 : Rep q13.stage b q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q13.run i))
                                                          (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q13.run i)) q16
                                                          (Rep.reidx q5 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Fin ρ.2) (Coeff c n) _ b _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Type) (GermKit.U.standard Type) _ (HFin (Clock.q c)) _ (fun i => Fin (q2 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :);
                                                          have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q19 (@Transfer.tr_std q13.stage Type ℕ) :);
                                                          have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q13.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Fin ρ.2))
                                                          (fun ρ => Fin ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2 i).val + 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Fin ρ.2) (Coeff c n) (Transfer.Prog.push
                                                          ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) b) (Deck (Clock.q c) (fixed ℕ)) (fun i =>
                                                          ⟨⟨⟨PUnit.unit, q2 (q13.run i)⟩, q4 (q13.run i)⟩, q14 i⟩) q18 q21 :); (Transfer.doneBase q13.stage _ q22 :) :); (Transfer.discharge _ _ (Coeff c n) _ _ q12 q23 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
                                                        exact Transfer.doneClose _ _ q28))

/-- Sum ray readings with positive integer coefficients times S. -/
def merge (W : Rays c I) (b : Coeff c n) := overlay W (charge b)
def testRay (W : Rays c I) (b : Coeff c n) (j : HFin c.q) (t : ℕˢ) :=
  overlay W (Deck.write (charge b) (hval j) t)

theorem merge_pose {W : Rays c I} (pose : ∀ i, Pose c P B (W i)) (b : Coeff c n) :
    Pose c P (bigger c n B) (merge W b) :=
  raw pose _ _ (by (suffices q0 : ∀ (capture : ℕ), ∀ {x11 : ℕ}, ∀ (x12 : Fin capture → Fin x11), ∀ (i : Fin capture), @LE.le ℕ _ ((fun i => (x12 i).val + 1) i) (@HAdd.hAdd ℕ ℕ ℕ _ x11 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q6 := GermKit.U.standard Type
                       let q7 := HFin (Clock.q c)
                       have q53 := fun (q26 : ShelfModel.Stage) => have q51 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q26 (Clock.q c) q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q27
                         (@Transfer.Prog.models_empty q26) q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => Fin (q27 i))
                         (@Transfer.Prog.models_empty q26) q32 :); have q49 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : Rep q26 n q29) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q29
                         (@Transfer.Prog.models_empty q26) q30 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin
                         (q29 i)) q33 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q48 := (fun (q38 : Reidx q26) (q39 : (i : ShelfModel.Sample) → Fin (q27 (q38.run i)) → Fin (q29 (q38.run i)))
                         (q40 : Rep q38.stage b q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q27 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q28 q38) :);
                         have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q29 (q38.run i)) q41 (Rep.reidx q30 q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Fin ρ.2)
                         (Coeff c n) _ b _ q39 q42 q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => Fin (q27 (q38.run i))) (@Transfer.Prog.models_empty q38.stage)
                         (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q44 (@Transfer.tr_std q38.stage Type ℕ) :);
                         have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q47 := (@Transfer.Prog.fits q38.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Fin ρ.2)) (fun ρ => Fin ρ.1.1.2 → ℕ)
                         (fun ρ i => (ρ.2 i).val + 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Fin ρ.2) (Coeff c n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) b) (Deck (Clock.q c) (fixed ℕ)) (fun i => ⟨⟨⟨PUnit.unit, q27 (q38.run i)⟩, q29 (q38.run i)⟩, q39 i⟩) q43 q46 :);
                         (Transfer.doneBase q38.stage _ q47 :) :); (Transfer.discharge _ _ (Coeff c n) _ _ q37 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q49 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26 Type ℕ) q51 :)
                       have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.q c) q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => Fin (q2 i))
                         (@Transfer.Prog.models_empty q1) q9 :); have q71 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4
                         (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin n) _ (fun i => Fin
                         (q4 i)) q10 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q70 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Fin (q2 (q15.run i)) → Fin (q4 (q15.run i)))
                         (q17 : Rep q15.stage b q16) => have q64 := (fun (q18 : NSA.Obj.El q7) (q19 : Reidx q15.stage) (q20 : (i : ShelfModel.Sample) → Fin (q2 (q15.run (q19.run i)))) (q21 : Rep q19.stage q18 q20) =>
                         have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q15.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q15) q19) :);
                         have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => Fin (q2 (q15.run (q19.run i))))
                         (@Transfer.Prog.models_empty q19.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (fixed ℕ) _ (fun i => ℕ) q24 (@Transfer.tr_std q19.stage Type ℕ) :);
                         have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q15.run (q19.run i))) q22 (Rep.reidx (Rep.reidx q5 q15) q19) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                         Fin ρ.1.2 → Fin ρ.2) (Coeff c n) _ b _ (fun i => q16 (q19.run i)) q54 (Rep.reidx q17 q19) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q55 :);
                         have q57 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q7 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) (fixed ℕ)) (charge b) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q15.run (q19.run i)))⟩, ℕ⟩) (fun i i_1 => (q16 (q19.run i) i_1).val + 1) q25 q56 :);
                         have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ q18 _ q20 q57 q21 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q7 (fixed ℕ) (charge b) q18) _ q58 :);
                         have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (charge b) q18) _ (fun i => (q16 (q19.run i) (q20 i)).val + 1) (@Transfer.Prog.models_empty q19.stage) q59 :);
                         have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
                         (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q5 q15) q19)) (@Transfer.tr_std _ ℕ _)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q4 (q15.run
                         (q19.run i)) + 1) q60 q61 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q62 :) :); have q65 := (@Transfer.tr_all q15.stage q7 (fun i => Fin (q2 (q15.run i))) (fun i => ieval (charge b) i ≤ n + 1)
                         (fun i i_1 => (q16 i i_1).val + 1 ≤ q4 (q15.run i) + 1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
                         (@Rep.reidx q1 _ _ _ q2 q3 q15))) q64 :); have q68 := (fun (q66 : ShelfModel.Sample) => @q0 (q2 (q15.run q66)) (q4 (q15.run q66)) (q16 q66) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q65 q68) :) :);
                         (Transfer.discharge _ _ (Coeff c n) _ _ q14 q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q73 :)
                       exact Transfer.doneClose _ _ q75); clear n merge_pose b; intro capture n b); intro i; dsimp; omega)

theorem test_pose {W : Rays c I} (pose : ∀ i, Pose c P B (W i))
    (b : Coeff c n) (j : HFin c.q) {t : ℕˢ} (ht : t ≤ n+1) :
    Pose c P (bigger c n B) (testRay W b j t) :=
  raw pose _ _ (by (suffices q0 : ∀ {x13 : ℕ}, ∀ {x14 : ℕ}, (@LE.le ℕ _ x13 (@HAdd.hAdd ℕ ℕ ℕ _ x14 (@OfNat.ofNat ℕ
                      (nat_lit 1) One.toOfNat1))) → ∀ (capture : ℕ), ∀ (x17 : Fin capture), ∀ (x18 : Fin capture → Fin x14), ∀ (i : Fin capture), @LE.le ℕ _ ((fun i => if i.val = x17.val then x13 else (fun i => (x18 i).val + 1) i) i)
                      (@HAdd.hAdd ℕ ℕ ℕ _ x14 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q19 := HFin (Clock.q c)
                       let q20 := GermKit.U.standard Type
                       let q35 := Deck.write (charge b) (hval j) t
                       have q38 := @Deck.write._proof_1 (fixed ℕ) (Clock.q c) (charge b) (hval j) t
                       have q73 := fun (q46 : ShelfModel.Stage) => have q71 := (fun (q47 : ShelfModel.Sample → ℕ) (q48 : Rep q46 (Clock.q c) q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q47
                         (@Transfer.Prog.models_empty q46) q48 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q19 _ (fun i => Fin (q47 i))
                         (@Transfer.Prog.models_empty q46) q52 :); have q69 := (fun (q49 : ShelfModel.Sample → ℕ) (q50 : Rep q46 n q49) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q49
                         (@Transfer.Prog.models_empty q46) q50 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (HFin n) _ (fun i => Fin
                         (q49 i)) q53 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q68 := (fun (q58 : Reidx q46) (q59 : (i : ShelfModel.Sample) → Fin (q47 (q58.run i)) → Fin (q49 (q58.run i)))
                         (q60 : Rep q58.stage b q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q47 (q58.run i)) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q48 q58) :);
                         have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q49 (q58.run i)) q61 (Rep.reidx q50 q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Fin ρ.2)
                         (Coeff c n) _ b _ q59 q62 q60 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q19 _ (fun i => Fin (q47 (q58.run i))) (@Transfer.Prog.models_empty q58.stage)
                         (@Transfer.Prog.rep_readType _ _ _ _ _ q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (fixed ℕ) _ (fun i => ℕ) q64 (@Transfer.tr_std q58.stage Type ℕ) :);
                         have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (@Transfer.Prog.fits q58.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Fin ρ.2)) (fun ρ => Fin ρ.1.1.2 → ℕ)
                         (fun ρ i => (ρ.2 i).val + 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Fin ρ.2) (Coeff c n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) b) (Deck (Clock.q c) (fixed ℕ)) (fun i => ⟨⟨⟨PUnit.unit, q47 (q58.run i)⟩, q49 (q58.run i)⟩, q59 i⟩) q63 q66 :);
                         (Transfer.doneBase q58.stage _ q67 :) :); (Transfer.discharge _ _ (Coeff c n) _ _ q57 q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type ℕ) q69 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type ℕ) q71 :)
                       have q101 := fun (q1 : ShelfModel.Stage) => have q99 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q2
                         (@Transfer.Prog.models_empty q1) q3 :); have q97 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4
                         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℕ 1) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                         (@instAddHy._proof_1 ℕ instAddNat n 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q4 i + 1) q6 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                         ρ.1.2 ≤ ρ.2) _ _ q10 :); have q96 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), q2 (q12.run i) ≤ q4 (q12.run i) + 1) => have q94 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q12.stage
                         (Clock.q c) q14) => have q92 := (fun (q16 : Reidx q12.stage) (q17 : (i : ShelfModel.Sample) → Fin (q14 (q16.run i))) (q18 : Rep q16.stage j q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                         Type) q20 _ q19 _ (fun i => Fin (q14 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                         (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx _ _ _ _ q14 q15 q16))) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q12.run (q16.run i)))
                         (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q12) q16) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _
                         (HFin n) _ (fun i => Fin (q4 (q12.run (q16.run i)))) q21 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q91 := (fun (q26 : Reidx q16.stage)
                         (q27 : (i : ShelfModel.Sample) → Fin (q14 (q16.run (q26.run i))) → Fin (q4 (q12.run (q16.run (q26.run i))))) (q28 : Rep q26.stage b q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                         (Clock.q c) _ (fun i => q14 (q16.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q15 q16) q26) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :);
                         have q85 := (fun (q31 : NSA.Obj.El q19) (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → Fin (q14 (q16.run (q26.run (q32.run i))))) (q34 : Rep q32.stage q31 q33) => have q36 := (Transfer.Prog.models_push _
                         (fun ρ => Type) q20 _ q19 _ (fun i => Fin (q14 (q16.run (q26.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                         (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q15 q16) q26) q32))) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (fixed ℕ) _ (fun i => ℕ) q36
                         (@Transfer.tr_std q32.stage Type ℕ) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) j) _ (@Transfer.Prog.models_push _ _ _ q19 _ j _ _ (@Transfer.Prog.models_push _
                         (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q15 q16) q26) q32)) (@Rep.reidx _ q19 _ j _ (@Rep.reidx _ q19 _ j q17 q18 q26) q32)) :);
                         have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q15 q16) q26) q32 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q14 (q16.run (q26.run (q32.run i))))
                         (@Transfer.Prog.models_empty q32.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q32.stage Type ℕ) :);
                         have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q17 (q26.run (q32.run i))).val) q42 q39 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q16) q26) q32 :);
                         have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ t _ (fun i => q2 (q12.run (q16.run (q26.run (q32.run i))))) q43 q44 :); have q74 := (Rep.reidx (Rep.reidx (Rep.reidx
                         (Rep.reidx q5 q12) q16) q26) q32 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q12.run (q16.run (q26.run (q32.run i))))) q41 q74 :); have q76 := (Transfer.Prog.models_push _
                         (fun ρ => Fin ρ.1.2 → Fin ρ.2) (Coeff c n) _ b _ (fun i => q27 (q32.run i)) q75 (Rep.reidx q28 q32) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q76 :);
                         have q78 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Deck (Clock.q c) (fixed ℕ)) (Transfer.Prog.push
                         ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q20
                         (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) (fixed ℕ)) (hval j)) t) (charge b) (fun i => ⟨⟨⟨⟨PUnit.unit, q14 (q16.run (q26.run (q32.run i)))⟩, ℕ⟩, (q17 (q26.run
                         (q32.run i))).val⟩, q2 (q12.run (q16.run (q26.run (q32.run i))))⟩) (fun i i_1 => (q27 (q32.run i) i_1).val + 1) q45 q77 :); have q79 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                         (fun ρ => ρ.1.2 → ρ.2) (Arr q19 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q19) (fixed ℕ)) q35 (fun i =>
                         ⟨⟨PUnit.unit, Fin (q14 (q16.run (q26.run (q32.run i))))⟩, ℕ⟩) (fun i i_1 => if i_1.val = (q17 (q26.run (q32.run i))).val then q2 (q12.run (q16.run (q26.run (q32.run i)))) else (q27 (q32.run i) i_1).val + 1) q37
                         (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q78) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q19 _ q31 _ q33 q79 q34 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q19
                         (fixed ℕ) q35 q31) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q35 q31) _ (fun i => if (q33 i).val = (q17 (q26.run (q32.run i))).val then q2 (q12.run (q16.run (q26.run
                         (q32.run i)))) else (q27 (q32.run i) (q33 i)).val + 1) (@Transfer.Prog.models_empty q32.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n + 1) _ (fun i => q4 (q12.run (q16.run
                         (q26.run (q32.run i)))) + 1) q82 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat n 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
                         (@Transfer.Prog.models_empty q32.stage) q74) (@Transfer.tr_std _ ℕ _))) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q83 :) :); have q86 := (@Transfer.tr_all q26.stage q19 (fun i => Fin (q14 (q16.run
                         (q26.run i)))) (fun i => ieval q35 i ≤ n + 1) (fun i i_1 => (if i_1.val = (q17 (q26.run i)).val then q2 (q12.run (q16.run (q26.run i))) else (q27 i i_1).val + 1) ≤ q4 (q12.run (q16.run (q26.run i))) + 1) q30 q85 :);
                         have q89 := (fun (q87 : ShelfModel.Sample) => q0 (q13 (q16.run (q26.run q87))) (q14 (q16.run (q26.run q87))) (q17 (q26.run q87)) (q27 q87) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q86 q89) :) :);
                         (Transfer.discharge _ _ (Coeff c n) _ _ q25 q91 :) :); (Transfer.discharge _ _ q19 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q14
                         (@Transfer.Prog.models_empty _) q15)) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℕ) q94 :) :); (Transfer.dischargeProof _ _ _ ht _ q11 q96 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q99 :)
                       exact Transfer.doneClose _ _ q101); clear n test_pose b j t ht; intro t n ht capture j b); intro i; dsimp; split <;> omega)

theorem merge_write (W : Rays c I) (b : Coeff c n) (j : HFin c.q) (t : HFin n) :
    merge W (Deck.write b (hval j) t) = testRay W b j (hval t+1) := by
  unfold merge testRay; congr 1
  (suffices q0 : ∀ (capture : ℕ), ∀ {x10 : ℕ}, ∀ (x11 : Fin capture), ∀ (x12 : Fin x10), ∀ (x13 : Fin capture → Fin x10), @Eq (Fin capture → ℕ) (fun i => ((fun i => if i.val = x11.val then x12 else x13 i) i).val + 1) (fun
     (i : Fin capture) => @ite ℕ (i.val = x11.val) _ (@HAdd.hAdd ℕ ℕ ℕ _ x12.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) ((fun i => (x13 i).val + 1) i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := HFin (Clock.q c)
      let q17 := GermKit.U.standard Type
      let q24 := Coeff c n
      let q40 := Deck.write b (hval j) t
      have q53 := fun (q25 : ShelfModel.Stage) => have q51 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q25 (Clock.q c) q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q26
        (@Transfer.Prog.models_empty q25) q27 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q9 _ (fun i => Fin (q26 i))
        (@Transfer.Prog.models_empty q25) q31 :); have q49 := (fun (q28 : ShelfModel.Sample → ℕ) (q29 : Rep q25 n q28) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q28 (@Transfer.Prog.models_empty q25) q29 :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin n) _ (fun i => Fin (q28 i)) q32 q34 :); have q36 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q48 := (fun (q37 : Reidx q25) (q38 : (i : ShelfModel.Sample) → Fin (q26 (q37.run i)) → Fin (q28 (q37.run i))) (q39 : Rep q37.stage q40 q38) => have q41 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q26 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q27 q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q28 (q37.run i)) q41
        (Rep.reidx q29 q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Fin ρ.2) q24 _ q40 _ q38 q42 q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q9 _ (fun i => Fin (q26 (q37.run i)))
        (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℕ) _ (fun i => ℕ) q44 (@Transfer.tr_std q37.stage Type ℕ) :);
        have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q47 := (@Transfer.Prog.fits q37.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Fin ρ.2)) (fun ρ => Fin ρ.1.1.2 → ℕ) (fun ρ i =>
        (ρ.2 i).val + 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Fin ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) q40) (Deck (Clock.q c) (fixed ℕ)) (fun i => ⟨⟨⟨PUnit.unit, q26 (q37.run i)⟩, q28 (q37.run i)⟩, q38 i⟩) q43 q46 :); (Transfer.doneBase q37.stage _ q47 :) :);
        (Transfer.discharge _ _ q24 _ _ q36 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℕ) q51 :)
      have q54 := @Deck.write._proof_1 (HFin n) (Clock.q c) b (hval j) t
      have q66 := @Deck.write._proof_1 (fixed ℕ) (Clock.q c) (charge b) (hval j) (hval t + 1)
      have q101 := fun (q74 : ShelfModel.Stage) => have q99 := (fun (q75 : ShelfModel.Sample → ℕ) (q76 : Rep q74 (Clock.q c) q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q75
        (@Transfer.Prog.models_empty q74) q76 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q9 _ (fun i => Fin (q75 i))
        (@Transfer.Prog.models_empty q74) q80 :); have q97 := (fun (q77 : ShelfModel.Sample → ℕ) (q78 : Rep q74 n q77) => have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q77 (@Transfer.Prog.models_empty q74) q78 :);
        have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin n) _ (fun i => Fin (q77 i)) q81 q83 :); have q85 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q96 := (fun (q86 : Reidx q74) (q87 : (i : ShelfModel.Sample) → Fin (q75 (q86.run i)) → Fin (q77 (q86.run i))) (q88 : Rep q86.stage b q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q75 (q86.run i)) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q76 q86) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q77 (q86.run i)) q89
        (Rep.reidx q78 q86) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Fin ρ.2) q24 _ b _ q87 q90 q88 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q9 _ (fun i => Fin (q75 (q86.run i)))
        (@Transfer.Prog.models_empty q86.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℕ) _ (fun i => ℕ) q92 (@Transfer.tr_std q86.stage Type ℕ) :);
        have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q93 :); have q95 := (@Transfer.Prog.fits q86.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Fin ρ.2)) (fun ρ => Fin ρ.1.1.2 → ℕ) (fun ρ i =>
        (ρ.2 i).val + 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Fin ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) b) (Deck (Clock.q c) (fixed ℕ)) (fun i => ⟨⟨⟨PUnit.unit, q75 (q86.run i)⟩, q77 (q86.run i)⟩, q87 i⟩) q91 q94 :); (Transfer.doneBase q86.stage _ q95 :) :);
        (Transfer.discharge _ _ q24 _ _ q85 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type ℕ) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type ℕ) q99 :)
      have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (Clock.q c) q2) => have q113 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q111 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : Rep q6.stage j q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q6.run i)) (@Transfer.Prog.models_empty q6.stage)
        (Rep.reidx q5 q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q110 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Fin (q4 (q6.run (q12.run i)))) (q14 : Rep q12.stage t q13) =>
        have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q2 (q6.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q6) q12) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ q9 _ (fun i => Fin (q2 (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) q16 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (HFin n) _ (fun i => Fin (q4 (q6.run (q12.run i)))) q18 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _
        (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q5 q6) q12))) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q109 := (fun (q21 : Reidx q12.stage)
        (q22 : (i : ShelfModel.Sample) → Fin (q2 (q6.run (q12.run (q21.run i)))) → Fin (q4 (q6.run (q12.run (q21.run i))))) (q23 : Rep q21.stage b q22) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _
        (fun i => q2 (q6.run (q12.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q12) q21) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q6.run
        (q12.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q21) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _
        (fun ρ => Type) q17 _ (HFin n) _ (fun i => Fin (q4 (q6.run (q12.run (q21.run i))))) q55 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) j) _ (@Transfer.Prog.models_push _ _ _ q9 _ j _ _ q55
        (@Rep.reidx _ q9 _ j _ (@Rep.reidx _ q9 _ j q7 q8 q12) q21)) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q7 (q12.run (q21.run i))).val) q58 q59 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (HFin n) _ t _ (fun i => q13 (q21.run i)) q60 (Rep.reidx q14 q21) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Deck (Clock.q c)
        (HFin n)) _ b _ q22 q61 q23 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q6.run (q12.run (q21.run i)))) q55 (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q12) q21) :);
        have q64 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → Fin ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) q40 (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q12.run (q21.run i)))⟩, q4 (q6.run (q12.run (q21.run i)))⟩) (fun i i_1 => if i_1.val = (q7 (q12.run (q21.run i))).val then q13
        (q21.run i) else q22 i i_1) q63 (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q62) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q64 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 n t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q56 (Rep.reidx q14 q21)) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval t) _ (fun i => (q13 (q21.run i)).val)
        (@Transfer.Prog.models_empty q21.stage) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q68 (@Transfer.tr_std q21.stage ℕ 1) :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat (hval t) 1) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q17 _ (fixed ℕ) _ (fun i => ℕ) q55 (@Transfer.tr_std q21.stage Type ℕ) :); have q72 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q7 (q12.run (q21.run i))).val) q71 q59 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ (hval t + 1) _ (fun i => (q13 (q21.run i)).val + 1) q72 q70 :);
        have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ (@Transfer.Prog.models_push _ _ _ q24 _ b _ q22 q63 q23) :); have q103 := (@Transfer.Prog.models_push q21.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ => Fin ρ.1.1.1.2 → ρ.1.1.2) (Deck (Clock.q c) (fixed ℕ)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (fixed ℕ)
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c))
        (fixed ℕ)) (hval j)) (hval t + 1)) (charge b) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q12.run (q21.run i)))⟩, ℕ⟩, (q7 (q12.run (q21.run i))).val⟩, (q13 (q21.run i)).val + 1⟩) (fun i i_1 => (q22 i i_1).val + 1) q73 q102 :);
        have q104 := (Transfer.tr_eq _ _ (charge q40) (Deck.write (charge b) (hval j) (hval t + 1)) _ _ q65 (Transfer.Prog.rep_read _ _ _ _ _ q66 _ q103) :); have q107 := (fun (q105 : ShelfModel.Sample) => @q0 (q2 (q6.run (q12.run
        (q21.run q105)))) (q4 (q6.run (q12.run (q21.run q105)))) (q7 (q12.run (q21.run q105))) (q13 (q21.run q105)) (q22 q105) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q104 q107) :) :);
        (Transfer.discharge _ _ q24 _ _ q20 q109 :) :); (Transfer.discharge _ _ (HFin n) _ _ q11 q110 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3)) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q115 :)
      exact Transfer.doneClose _ _ q117); clear n merge_write b j t; intro capture n j t b); funext; dsimp; split <;> rfl

private theorem delta_sum {k : ℕ} (j : Fin k) {f g : Fin k → ℕ} {d : ℕ}
    (h : ∀ i, f i = g i + if i = j then d else 0) :
    ∑ i, f i = (∑ i, g i) + d := by simp [h, Finset.sum_add_distrib]

theorem test_succ (W : Rays c I) (b : Coeff c n) (j : HFin c.q) (t : ℕˢ) (x : Page I) :
    ifst (testRay W b j (t+1)) x =
    ifst (testRay W b j t) x + c.S * ifst (W j) x := by
  (suffices q0 : ∀ {x10 : Type}, ∀ (capture : ℕ), ∀ (x12 : ℕ), ∀ (x13 : Fin capture), ∀ (x14 : ℕ), ∀ {x15 : ℕ}, ∀ (x16 : Fin capture → Fin x15), ∀ (x17 : Fin capture → ((x10 → ℝ) → ℕ) × ((x10 → ℝ) → ℕ)), ∀ (x18 : x10 → ℝ), @Eq ℕ (@Prod.fst
     ((x10 → ℝ) → ℕ) ((x10 → ℝ) → ℕ) (@Prod.mk ((x10 → ℝ) → ℕ) ((x10 → ℝ) → ℕ) (fun (x19 : x10 → ℝ) => @Finset.sum (Fin capture) ℕ _ Finset.univ (fun (i : Fin capture) => @HMul.hMul ℕ ℕ ℕ _ (@HMul.hMul ℕ ℕ ℕ _ x12 ((fun (i : Fin capture) =>
     @ite Nat (@Eq Nat (@Fin.val capture i) (@Fin.val capture x13)) (instDecidableEqNat (@Fin.val capture i) (@Fin.val capture x13)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x14 (@OfNat.ofNat Nat (nat_lit 1)
     (@One.toOfNat1 Nat Nat.instOne))) ((fun (i : Fin capture) => @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val x15 (x16 i)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i)) i)) ((x17 i).1 x19))) (fun
     (x19 : x10 → ℝ) => @Finset.sum (Fin capture) ℕ _ Finset.univ (fun (i : Fin capture) => @HMul.hMul ℕ ℕ ℕ _ (@HMul.hMul ℕ ℕ ℕ _ x12 ((fun (i : Fin capture) => @ite Nat (@Eq Nat (@Fin.val capture i) (@Fin.val capture x13))
     (instDecidableEqNat (@Fin.val capture i) (@Fin.val capture x13)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) x14 (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))) ((fun (i : Fin capture) => @HAdd.hAdd Nat Nat Nat
     (@instHAdd Nat instAddNat) (@Fin.val x15 (x16 i)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) i)) i)) ((x17 i).2 x19)))) x18) ((fun x => ∑ i, x12 * (fun i => if i.val = x13.val then x14 else (fun i =>
     (x16 i).val + 1) i) i * (x17 i).1 x, fun x => ∑ i, x12 * (fun i => if i.val = x13.val then x14 else (fun i => (x16 i).val + 1) i) i * (x17 i).2 x).1 x18 + x12 * (x17 x13).1 x18) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q12 := HFin (Clock.q c)
      let q42 := Rays c I
      let q49 := t + 1
      let q50 := testRay W b j q49
      let q51 := ifst q50
      let q71 := Deck (Clock.q c) (fixed ℕ)
      let q72 := Deck.write (charge b) (hval j) q49
      have q110 := fun (q58 : ShelfModel.Stage) => have q108 := (fun (q59 : ShelfModel.Sample → ℕ) (q60 : Rep q58 (Clock.S c) q59) => have q106 := (fun (q61 : ShelfModel.Sample → ℕ) (q62 : Rep q58 (Clock.q c) q61) =>
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q61 (@Transfer.Prog.models_empty q58) q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q63 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Fin (q61 i)) (@Transfer.Prog.models_empty q58) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q65
        (@Transfer.tr_std q58 Type ℕ) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :); have q105 := (fun (q68 : Reidx q58) (q69 : (i : ShelfModel.Sample) → Fin (q61 (q68.run i)) → ℕ)
        (q70 : Rep q68.stage q72 q69) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Fin (q61 (q68.run i))) (@Transfer.Prog.models_empty q68.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx q58 _ _ _ q61 q62 q68))) :); have q103 := (fun (q73 : ShelfModel.Sample → Type) (q74 : Rep q68.stage I q73) =>
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q73 (@Transfer.Prog.models_empty q68.stage) q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q76
        (@Transfer.tr_std q68.stage Type ℝ) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q73 i → ℝ)
        (@Transfer.Prog.models_empty q68.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q79 (@Transfer.tr_std q68.stage Type ℕ) :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q73 i → ℝ) → ℕ) (@Transfer.Prog.models_empty q68.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ (Meter I) _ (fun i => (q73 i → ℝ) → ℕ) q82 q81 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _ (fun i =>
        ((q73 i → ℝ) → ℕ) × ((q73 i → ℝ) → ℕ)) q75 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q102 := (fun (q87 : Reidx q68.stage) (q88 : (i : ShelfModel.Sample) → Fin (q61 (q68.run
        (q87.run i))) → ((q73 (q87.run i) → ℝ) → ℕ) × ((q73 (q87.run i) → ℝ) → ℕ)) (q89 : Rep q87.stage W q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q73 (q87.run i))
        (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q74 q87) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q61 (q68.run (q87.run i))) q90 (Rep.reidx (Rep.reidx q62 q68) q87) :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ (fun i => q59 (q68.run (q87.run i))) q91 (Rep.reidx (Rep.reidx q60 q68) q87) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.2 → ℕ) q71 _ q72 _ (fun i => q69 (q87.run i)) q92 (Rep.reidx q70 q87) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) q42 _ W _ q88 q93 q89 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q73 (q87.run i) → ℝ) (@Transfer.Prog.models_empty q87.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q90
        (@Transfer.tr_std _ Type ℝ))) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q95 (@Transfer.tr_std q87.stage Type ℕ) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q73 (q87.run i) → ℝ) → ℕ) (@Transfer.Prog.models_empty q87.stage) q97 :); have q99 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q73 (q87.run i) → ℝ) → ℕ) q98 q97 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :); have q101 := (@Transfer.Prog.fits q87.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
        ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
        Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) q42 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) q71 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) q72) W) (Ray I) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q73
        (q87.run i)⟩, q61 (q68.run (q87.run i))⟩, q59 (q68.run (q87.run i))⟩, q69 (q87.run i)⟩, q88 i⟩) q94 q100 :); (Transfer.doneBase q87.stage _ q101 :) :); (Transfer.discharge _ _ q42 _ _ q86 q102 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68.stage (Type 1) Type) q103 :) :); (Transfer.discharge _ _ q71 _ _ q67 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 Type ℕ) q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 Type ℕ) q108 :)
      have q115 := @Deck.write._proof_1 (fixed ℕ) (Clock.q c) (charge b) (hval j) q49
      have q154 := fun (q127 : ShelfModel.Stage) => have q152 := (fun (q128 : ShelfModel.Sample → ℕ) (q129 : Rep q127 (Clock.q c) q128) => have q132 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q128
        (@Transfer.Prog.models_empty q127) q129 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Fin (q128 i))
        (@Transfer.Prog.models_empty q127) q133 :); have q150 := (fun (q130 : ShelfModel.Sample → ℕ) (q131 : Rep q127 n q130) => have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q130
        (@Transfer.Prog.models_empty q127) q131 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q130 i)) q134 q136 :);
        have q138 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q137 :); have q149 := (fun (q139 : Reidx q127) (q140 : (i : ShelfModel.Sample) → Fin (q128 (q139.run i)) → Fin (q130 (q139.run i)))
        (q141 : Rep q139.stage b q140) => have q142 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q128 (q139.run i)) (@Transfer.Prog.models_empty q139.stage) (Rep.reidx q129 q139) :);
        have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q130 (q139.run i)) q142 (Rep.reidx q131 q139) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Fin ρ.2)
        (Coeff c n) _ b _ q140 q143 q141 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Fin (q128 (q139.run i))) (@Transfer.Prog.models_empty q139.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q142) :);
        have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q145 (@Transfer.tr_std q139.stage Type ℕ) :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q146 :);
        have q148 := (@Transfer.Prog.fits q139.stage ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × (Fin ρ.1.2 → Fin ρ.2)) (fun ρ => Fin ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2 i).val + 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
        Fin ρ.1.2 → Fin ρ.2) (Coeff c n) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) n) b) q71 (fun i => ⟨⟨⟨PUnit.unit, q128
        (q139.run i)⟩, q130 (q139.run i)⟩, q140 i⟩) q144 q147 :); (Transfer.doneBase q139.stage _ q148 :) :); (Transfer.discharge _ _ (Coeff c n) _ _ q138 q149 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q127 Type ℕ) q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127 Type ℕ) q152 :)
      let q163 := ProdObj (Meter I) (Meter I)
      let q172 := ifst (testRay W b j t)
      let q173 := ieval (ifst (ieval W j)) x
      have q174 := @instAddHy._proof_1 ℕ instAddNat (ieval q172 x) (Clock.S c * q173)
      have q175 := @ifst._proof_1 (Meter I) (Meter I) (testRay W b j t)
      let q189 := Deck.write (charge b) (hval j) t
      have q227 := fun (q176 : ShelfModel.Stage) => have q225 := (fun (q177 : ShelfModel.Sample → ℕ) (q178 : Rep q176 (Clock.S c) q177) => have q223 := (fun (q179 : ShelfModel.Sample → ℕ) (q180 : Rep q176 (Clock.q c) q179) =>
        have q181 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ q179 (@Transfer.Prog.models_empty q176) q180 :); have q182 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q181 :);
        have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Fin (q179 i)) (@Transfer.Prog.models_empty q176) q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q183
        (@Transfer.tr_std q176 Type ℕ) :); have q185 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q184 :); have q222 := (fun (q186 : Reidx q176) (q187 : (i : ShelfModel.Sample) → Fin (q179 (q186.run i)) → ℕ)
        (q188 : Rep q186.stage q189 q187) => have q192 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _ (fun i => Fin (q179 (q186.run i))) (@Transfer.Prog.models_empty q186.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q186.stage) (@Rep.reidx q176 _ _ _ q179 q180 q186))) :); have q220 := (fun (q190 : ShelfModel.Sample → Type) (q191 : Rep q186.stage I q190) =>
        have q193 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q190 (@Transfer.Prog.models_empty q186.stage) q191 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q193
        (@Transfer.tr_std q186.stage Type ℝ) :); have q195 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q194 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q190 i → ℝ)
        (@Transfer.Prog.models_empty q186.stage) q195 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q196 (@Transfer.tr_std q186.stage Type ℕ) :); have q198 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q190 i → ℝ) → ℕ) (@Transfer.Prog.models_empty q186.stage) q198 :); have q200 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q190 i → ℝ) → ℕ) q199 q198 :); have q201 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _
        (fun i => ((q190 i → ℝ) → ℕ) × ((q190 i → ℝ) → ℕ)) q192 q201 :); have q203 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q202 :); have q219 := (fun (q204 : Reidx q186.stage) (q205 : (i : ShelfModel.Sample) → Fin (q179
        (q186.run (q204.run i))) → ((q190 (q204.run i) → ℝ) → ℕ) × ((q190 (q204.run i) → ℝ) → ℕ)) (q206 : Rep q204.stage W q205) => have q207 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q190 (q204.run i))
        (@Transfer.Prog.models_empty q204.stage) (Rep.reidx q191 q204) :); have q208 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q179 (q186.run (q204.run i))) q207 (Rep.reidx
        (Rep.reidx q180 q186) q204) :); have q209 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ (fun i => q177 (q186.run (q204.run i))) q208 (Rep.reidx (Rep.reidx q178 q186) q204) :);
        have q210 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → ℕ) q71 _ q189 _ (fun i => q187 (q204.run i)) q209 (Rep.reidx q188 q204) :); have q211 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) q42 _ W _ q205 q210 q206 :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q190 (q204.run i) → ℝ)
        (@Transfer.Prog.models_empty q204.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q207 (@Transfer.tr_std _ Type ℝ))) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (fixed ℕ) _ (fun i => ℕ) q212 (@Transfer.tr_std q204.stage Type ℕ) :); have q214 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q213 :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _
        (fun i => (q190 (q204.run i) → ℝ) → ℕ) (@Transfer.Prog.models_empty q204.stage) q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q190 (q204.run i) → ℝ) → ℕ) q215 q214 :);
        have q217 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q216 :); have q218 := (@Transfer.Prog.fits q204.stage
        ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) × (Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ))) (fun ρ => ((ρ.1.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.1.2 → ℝ) → ℕ)) (fun ρ => (fun x =>
        ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).1 x, fun x => ∑ i, ρ.1.1.2 * ρ.1.2 i * (ρ.2 i).2 x)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × (Fin ρ.1.2 → ℕ)) (fun ρ =>
        Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) q42 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) q71 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) q189) W) (Ray I) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q190
        (q204.run i)⟩, q179 (q186.run (q204.run i))⟩, q177 (q186.run (q204.run i))⟩, q187 (q204.run i)⟩, q205 i⟩) q211 q217 :); (Transfer.doneBase q204.stage _ q218 :) :); (Transfer.discharge _ _ q42 _ _ q203 q219 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q186.stage (Type 1) Type) q220 :) :); (Transfer.discharge _ _ q71 _ _ q185 q222 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q176 Type ℕ) q223 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q176 Type ℕ) q225 :)
      have q228 := @Deck.write._proof_1 (fixed ℕ) (Clock.q c) (charge b) (hval j) t
      have q238 := @instMulHy._proof_1 ℕ instMulNat (Clock.S c) q173
      have q239 := @ieval._proof_1 (Page I) (fixed ℕ) (ifst (ieval W j)) x
      have q275 := fun (q1 : ShelfModel.Stage) => have q273 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q271 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 (Clock.q c) q5) => have q269 := (fun
        (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 (Clock.S c) q7) => have q267 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q5 (q9.run i))) (q11 : Rep q9.stage j q10) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q12 _ (fun i => Fin (q5 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage)
        (@Rep.reidx q1 _ _ _ q5 q6 q9))) :); have q265 := (fun (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q9.stage t q13) => have q263 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q9.stage n q15) =>
        have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q15 (@Transfer.Prog.models_empty q9.stage) q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin n) _ (fun i => Fin (q15 i)) q17 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q262 := (fun (q22 : Reidx q9.stage)
        (q23 : (i : ShelfModel.Sample) → Fin (q5 (q9.run (q22.run i))) → Fin (q15 (q22.run i))) (q24 : Rep q22.stage b q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q5 (q9.run
        (q22.run i))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx q6 q9) q22) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q12 _
        (fun i => Fin (q5 (q9.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q9.run (q22.run i))) (@Transfer.Prog.models_empty q22.stage)
        (Rep.reidx (Rep.reidx q3 q9) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q28 (@Transfer.tr_std q22.stage Type ℝ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q2 (q9.run (q22.run i)) → ℝ) (@Transfer.Prog.models_empty q22.stage) q30 :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q31 (@Transfer.tr_std q22.stage Type ℕ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
        (Meter I) _ (fun i => (q2 (q9.run (q22.run i)) → ℝ) → ℕ) (@Transfer.Prog.models_empty q22.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q2 (q9.run
        (q22.run i)) → ℝ) → ℕ) q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _ (fun i => ((q2 (q9.run
        (q22.run i)) → ℝ) → ℕ) × ((q2 (q9.run (q22.run i)) → ℝ) → ℕ)) q27 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q261 := (fun (q39 : Reidx q22.stage) (q40 : (i : ShelfModel.Sample) → Fin
        (q5 (q9.run (q22.run (q39.run i)))) → ((q2 (q9.run (q22.run (q39.run i))) → ℝ) → ℕ) × ((q2 (q9.run (q22.run (q39.run i))) → ℝ) → ℕ)) (q41 : Rep q39.stage W q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
        (fun i => q2 (q9.run (q22.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q22) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q43
        (@Transfer.tr_std q39.stage Type ℝ) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q260 := (fun (q46 : Reidx q39.stage) (q47 : (i : ShelfModel.Sample) → q2 (q9.run (q22.run (q39.run
        (q46.run i)))) → ℝ) (q48 : Rep q46.stage x q47) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q22) q39) q46 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q9.run (q22.run
        (q39.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q53 (@Transfer.tr_std q46.stage Type ℝ) :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Page I) _ (fun i => q2 (q9.run (q22.run (q39.run (q46.run i)))) → ℝ)
        (@Transfer.Prog.models_empty q46.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q56 (@Transfer.tr_std q46.stage Type ℕ) :); have q111 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q9) q22) q39) q46 :); have q112 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q9) q22) q39) q46 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q5 (q9.run (q22.run
        (q39.run (q46.run i))))) q53 q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ (fun i => q7 (q9.run (q22.run (q39.run (q46.run i))))) q113 q111 :); have q116 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ (Clock.q c) _ (fun i => q5 (q9.run (q22.run (q39.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) q112 :); have q117 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q22) q39) q46 :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) q12 _ j _ (fun i => q10 (q22.run (q39.run (q46.run i)))) q116 q117 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.q c) j) _ q118 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℕ) _ (fun i => ℕ) q116 (@Transfer.tr_std q46.stage Type ℕ) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q10
        (q22.run (q39.run (q46.run i)))).val) q120 q119 :); have q122 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q22) q39) q46 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ (fun i => q13 (q22.run (q39.run
        (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q123 (@Transfer.tr_std q46.stage ℕ 1) :);
        have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat t 1) _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (fixed ℕ) _ q49 _ (fun i => q13 (q22.run (q39.run
        (q46.run i))) + 1) q121 q125 :); have q155 := (Rep.reidx (Rep.reidx (Rep.reidx q16 q22) q39) q46 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q15 (q22.run (q39.run (q46.run i)))) q116 q155 :);
        have q157 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2 → Fin ρ.2) (Coeff c n) _ b _ (fun i => q23 (q39.run (q46.run i))) q156 (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b q23 q24 q39) q46) :);
        have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q154) _ q157 :); have q159 := (@Transfer.Prog.models_push q46.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) × ρ.1.2) (fun ρ =>
        Fin ρ.1.1.1.2 → ρ.1.1.2) q71 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ℕ) (fun ρ => ρ.1.2) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.q c)) (fixed ℕ)) (hval j)) q49) (charge b) (fun i => ⟨⟨⟨⟨PUnit.unit, q5 (q9.run (q22.run (q39.run
        (q46.run i))))⟩, ℕ⟩, (q10 (q22.run (q39.run (q46.run i)))).val⟩, q13 (q22.run (q39.run (q46.run i))) + 1⟩) (fun i i_1 => (q23 (q39.run (q46.run i)) i_1).val + 1) q126 q158 :); have q160 := (@Transfer.Prog.models_push q46.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) q71 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) q72 (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q22.run (q39.run (q46.run i))))⟩, q5 (q9.run (q22.run (q39.run (q46.run i))))⟩, q7 (q9.run
        (q22.run (q39.run (q46.run i))))⟩) (fun i i_1 => if i_1.val = (q10 (q22.run (q39.run (q46.run i)))).val then q13 (q22.run (q39.run (q46.run i))) + 1 else (q23 (q39.run (q46.run i)) i_1).val + 1) q114
        (Transfer.Prog.rep_read _ _ _ _ _ q115 _ q159) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) q42 _ W _ (fun i => q40 (q46.run i)) q160
        (@Rep.reidx _ q42 _ W q40 q41 q46) :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ q161 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q2 (q9.run (q22.run
        (q39.run (q46.run i)))) → ℝ) → ℕ) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q57) :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :);
        have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Meter I) _ (fun i => (q2 (q9.run (q22.run (q39.run (q46.run i)))) → ℝ) → ℕ) q164 q165 :); have q167 := (@Transfer.Prog.models_push q46.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q163 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Meter I)) (Meter I)) q50
        (fun i => ⟨⟨PUnit.unit, (q2 (q9.run (q22.run (q39.run (q46.run i)))) → ℝ) → ℕ⟩, (q2 (q9.run (q22.run (q39.run (q46.run i)))) → ℝ) → ℕ⟩) (fun i => (fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run (q46.run i)))) * if i_1.val = (q10
        (q22.run (q39.run (q46.run i)))).val then q13 (q22.run (q39.run (q46.run i))) + 1 else (q23 (q39.run (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).1 x, fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run
        (q46.run i)))) * if i_1.val = (q10 (q22.run (q39.run (q46.run i)))).val then q13 (q22.run (q39.run (q46.run i))) + 1 else (q23 (q39.run (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).2 x)) q166 q162 :);
        have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (Meter I) (Meter I) q50) _ q167 :); have q169 := (@Transfer.Prog.models_push q46.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Page I)
        (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) q51 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q22.run (q39.run
        (q46.run i)))) → ℝ⟩, ℕ⟩) (fun i => (fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run (q46.run i)))) * if i_1.val = (q10 (q22.run (q39.run (q46.run i)))).val then q13 (q22.run (q39.run (q46.run i))) + 1 else (q23 (q39.run
        (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).1 x, fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run (q46.run i)))) * if i_1.val = (q10 (q22.run (q39.run (q46.run i)))).val then q13 (q22.run (q39.run (q46.run i))) + 1 else (q23
        (q39.run (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).2 x).1) q57 q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ q47 q169 q48 :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 (Page I) (fixed ℕ) q51 x) _ q170 :); have q229 := (Transfer.Prog.rep_read _ _ _ _ _ q228 _ (@Transfer.Prog.models_push _ _ _ q71 _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q121 q122) q158) :);
        have q230 := (@Transfer.Prog.models_push q46.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) q71 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (Clock.q c)) (Clock.S c)) q189 (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run (q22.run (q39.run (q46.run i))))⟩, q5 (q9.run
        (q22.run (q39.run (q46.run i))))⟩, q7 (q9.run (q22.run (q39.run (q46.run i))))⟩) (fun i i_1 => if i_1.val = (q10 (q22.run (q39.run (q46.run i)))).val then q13 (q22.run (q39.run (q46.run i))) else (q23 (q39.run
        (q46.run i)) i_1).val + 1) q114 q229 :); have q231 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2 → ((ρ.1.1.1.2 → ℝ) → ℕ) × ((ρ.1.1.1.2 → ℝ) → ℕ)) q42 _ W _ (fun i => q40 (q46.run i)) q230
        (@Rep.reidx _ q42 _ W q40 q41 q46) :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q227) _ q231 :); have q233 := (@Transfer.Prog.models_push q46.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 × ρ.2) q163 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Meter I)) (Meter I)) (testRay W b j t) (fun i => ⟨⟨PUnit.unit, (q2 (q9.run
        (q22.run (q39.run (q46.run i)))) → ℝ) → ℕ⟩, (q2 (q9.run (q22.run (q39.run (q46.run i)))) → ℝ) → ℕ⟩) (fun i => (fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run (q46.run i)))) * if i_1.val = (q10 (q22.run (q39.run
        (q46.run i)))).val then q13 (q22.run (q39.run (q46.run i))) else (q23 (q39.run (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).1 x, fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run (q46.run i)))) * if i_1.val = (q10 (q22.run
        (q39.run (q46.run i)))).val then q13 (q22.run (q39.run (q46.run i))) else (q23 (q39.run (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).2 x)) q166 q232 :); have q234 := (@Transfer.Prog.models_push q46.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Page I) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I))
        (fixed ℕ)) q172 (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q22.run (q39.run (q46.run i)))) → ℝ⟩, ℕ⟩) (fun i => (fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run (q46.run i)))) * if i_1.val = (q10 (q22.run (q39.run (q46.run i)))).val then q13
        (q22.run (q39.run (q46.run i))) else (q23 (q39.run (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).1 x, fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run (q46.run i)))) * if i_1.val = (q10 (q22.run (q39.run
        (q46.run i)))).val then q13 (q22.run (q39.run (q46.run i))) else (q23 (q39.run (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).2 x).1) q57 (Transfer.Prog.rep_read _ _ _ _ _ q175 _ q233) :);
        have q235 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ q47 q234 q48 :); have q236 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Page I) (fixed ℕ) q172 x) _ q235 :);
        have q237 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval q172 x) _ (fun i => (fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run (q46.run i)))) * if i_1.val = (q10 (q22.run (q39.run (q46.run i)))).val then q13 (q22.run
        (q39.run (q46.run i))) else (q23 (q39.run (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).1 x, fun x => ∑ i_1, (q7 (q9.run (q22.run (q39.run (q46.run i)))) * if i_1.val = (q10 (q22.run (q39.run (q46.run i)))).val then q13
        (q22.run (q39.run (q46.run i))) else (q23 (q39.run (q46.run i)) i_1).val + 1) * (q40 (q46.run i) i_1).2 x).1 (q47 i)) (@Transfer.Prog.models_empty q46.stage) q236 :); have q240 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q12 _ (fun i => Fin (q5 (q9.run (q22.run (q39.run (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q116) :); have q241 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q166 :); have q242 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Ray I) _ (fun i => ((q2 (q9.run (q22.run (q39.run (q46.run i)))) → ℝ) → ℕ) × ((q2 (q9.run (q22.run (q39.run
        (q46.run i)))) → ℝ) → ℕ)) q240 q241 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q12 (Ray I)) _ W _ (fun i => q40 (q46.run i)) q242 (Rep.reidx q41 q46) :); have q244 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q12 _ j _ (fun i => q10 (q22.run (q39.run (q46.run i)))) q243 q117 :); have q245 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q12 (Ray I) W j) _ q244 :); have q246 := (@Transfer.Prog.models_push q46.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q163 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Meter I)) (Meter I)) (ieval W j)
        (fun i => ⟨⟨PUnit.unit, (q2 (q9.run (q22.run (q39.run (q46.run i)))) → ℝ) → ℕ⟩, (q2 (q9.run (q22.run (q39.run (q46.run i)))) → ℝ) → ℕ⟩) (fun i => q40 (q46.run i) (q10 (q22.run (q39.run (q46.run i))))) q166 q245 :);
        have q247 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 (Meter I) (Meter I) (ieval W j)) _ q246 :); have q248 := (@Transfer.Prog.models_push q46.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Page I)
        (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Page I)) (fixed ℕ)) (ifst (ieval W j)) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q22.run
        (q39.run (q46.run i)))) → ℝ⟩, ℕ⟩) (fun i => (q40 (q46.run i) (q10 (q22.run (q39.run (q46.run i))))).1) q57 q247 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Page I) _ x _ q47 q248 q48 :);
        have q250 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.S c) _ (fun i => q7 (q9.run (q22.run (q39.run (q46.run i))))) (@Transfer.Prog.models_empty q46.stage) q111 :); have q251 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q173 _ (fun i => (q40 (q46.run i) (q10 (q22.run (q39.run (q46.run i))))).1 (q47 i)) q250 (Transfer.Prog.rep_read _ _ _ _ _ q239 _ q249) :); have q252 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (Clock.S c * q173) _ (fun i => q7 (q9.run (q22.run (q39.run (q46.run i)))) * (q40 (q46.run i) (q10 (q22.run (q39.run (q46.run i))))).1 (q47 i)) q237 (Transfer.Prog.rep_read _ _ _ _ _ q238 _ q251) :); have q253 := (Transfer.tr_eq _ _
        (ieval q51 x) _ _ _ q171 (Transfer.Prog.rep_read _ _ _ _ _ q174 _ q252) :); have q258 : (∀ (q254 : ShelfModel.Sample), (fun x => ∑ i, q7 (q9.run (q22.run (q39.run (q46.run q254)))) * (fun i => if i.val = (q10 (q22.run (q39.run
                                                                                      (q46.run q254)))).val then q13 (q22.run (q39.run (q46.run q254))) + 1 else (fun i => (q23 (q39.run (q46.run q254)) i).val + 1) i) i * (q40
                                                                                      (q46.run q254) i).1 x, fun x => ∑ i, q7 (q9.run (q22.run (q39.run (q46.run q254)))) * (fun i => if i.val = (q10 (q22.run (q39.run
                                                                                      (q46.run q254)))).val then q13 (q22.run (q39.run (q46.run q254))) + 1 else (fun i => (q23 (q39.run (q46.run q254)) i).val + 1) i) i * (q40
                                                                                      (q46.run q254) i).2 x).1 (q47 q254) = (fun x => ∑ i, q7 (q9.run (q22.run (q39.run (q46.run q254)))) * (fun i => if i.val = (q10 (q22.run (q39.run
                                                                                      (q46.run q254)))).val then q13 (q22.run (q39.run (q46.run q254))) else (fun i => (q23 (q39.run (q46.run q254)) i).val + 1) i) i * (q40
                                                                                      (q46.run q254) i).1 x, fun x => ∑ i, q7 (q9.run (q22.run (q39.run (q46.run q254)))) * (fun i => if i.val = (q10 (q22.run (q39.run
                                                                                      (q46.run q254)))).val then q13 (q22.run (q39.run (q46.run q254))) else (fun i => (q23 (q39.run (q46.run q254)) i).val + 1) i) i * (q40
                                                                                      (q46.run q254) i).2 x).1 (q47 q254) + q7 (q9.run (q22.run (q39.run (q46.run q254)))) * (q40 (q46.run q254) (q10 (q22.run (q39.run (q46.run q254))))).1
                                                                                      (q47 q254)) := (fun (q254 : ShelfModel.Sample) => let q255 := (q22.run (q39.run (q46.run q254)) :); let q256 := (q9.run q255 :); (@q0 (q2 q256) (q5 q256)
        (q7 q256) (q10 q255) (q13 q255) (q15 q255) (q23 (q39.run (q46.run q254))) (q40 (q46.run q254)) (q47 q254) :) :); (Transfer.doneBase q46.stage _ (Transfer.finish _ _ q253 q258) :) :); (Transfer.discharge _ _
        (Page I) _ _ q45 q260 :) :); (Transfer.discharge _ _ q42 _ _ q38 q261 :) :); (Transfer.discharge _ _ (Coeff c n) _ _ q21 q262 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q263 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q265 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q5
        (@Transfer.Prog.models_empty q1) q6)) q267 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q269 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q271 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q273 :)
      exact Transfer.doneClose _ _ q275); clear I n test_succ W b j t x; intro I capture capture j t n b W x)
  apply delta_sum j; intro i; dsimp
  by_cases e : i = j
  · subst i; simp; ring
  · simp [e,Fin.val_inj]

end OAI.NumberTheory.EllipticRank.SAM
