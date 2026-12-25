-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.SAM.Rise
public import OAI.NumberTheory.EllipticRank.SAM.Dawn

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
variable {c : Clock G} {I D : NSA.Obj.{0}} {P : ℝˢ} {ε K : G.R}

structure Short (c : Clock G) (I : NSA.Obj.{0}) : Prop where
  bits : ∃ n, Bits I n
  bound : (hcard I : ℝˢ) ≼ₐ[(c.q:ℝˢ)] 1

theorem Short.slim (s : Short c I) : Slim c I := (tiny_of_poly s.bits s.bound).slim
theorem Short.small (s : Short c I) : G.Small I := ⟨s.slim.finite,by (set_option backward.isDefEq.respectTransparency false in
                                                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                      let q4 := Tropic.Step.one q3
                                                                      have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (hnatCast (Clock.q c)) (Scale.v G) q4) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                                      have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                        (Scale.v G)) fun h => hnatCast (hcard I)) }) 1 (Scale.v G) 7 rfl rfl
                                                                      have q9 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                        (Scale.v G)) fun h => hnatCast (hcard I)) }) 2 (Tropic.Step.cost q3 (Scale.v G)) 7 rfl rfl
                                                                      have q10 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.q c)) (Scale.v G))
                                                                      have q11 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q3) _ _ q8 _ _ q9 (Tropic.Step.cost_lb q3 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q10
                                                                      have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _
                                                                        (@Tropic.Mag.rootMark q3 _))) _ q11
                                                                      have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ (@Tropic.spot_intro q3 _ 0 q4 7 rfl rfl))) _ q12
                                                                      have q14 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                        (Scale.v G)) fun h => hnatCast (hcard I)) }) 0 q4 7 rfl rfl
                                                                      have q15 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                        (Scale.v G)) fun h => hnatCast (hcard I)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                      have q17 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                        (Scale.v G)) fun h => hnatCast (hcard I)) }) 3 (hnatCast (hcard I)) 7 rfl rfl
                                                                      have q18 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (hnatCast (Clock.q c)) (Scale.v G))
                                                                      have q20 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Scale.v G) (Tropic.fork q3 2 (fun h => Tropic.Step.cost q3
                                                                        (Scale.v G)) fun h => hnatCast (hcard I)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                                      have q23 := fun (q1 : ¬Scale.Mod G (hnatCast (hcard I))) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (hnatCast (hcard I)) q4 q1 :);
                                                                        have q6 := (Tropic.Step.cmp_link q3 (hnatCast (Clock.q c)) (hnatCast (hcard I)) q4 (bound s) q5 :);
                                                                        have q16 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q8 q7 q6 _ q13 q15 :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q14 (bound s) q5
                                                                        (Tropic.Mag.leftMark _ _ _ _ q18) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ q17 q1 q6 _ q19 q20 :);
                                                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q21) :)
                                                                      exact Classical.byContradiction q23)⟩

def blank : D ⟶ᵢ Play I D := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => (delta% (delta% ρ.1).2) → (delta% (delta% ρ.1).2) × (((delta% ρ.2) → ℝ) → ℤ)) (fun ρ d => (d, fun x => 0)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D) I) (Arr D (Play I D)) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ D _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q19 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4
                                    (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q1 Type ℝ) :);
                                    have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr I (fixed ℝ)) _ (fun i => q4 i → ℝ)
                                    (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℤ) _ (fun i => ℤ) q10 (@Transfer.tr_std q1 Type ℤ) :);
                                    have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Arr (Arr I (fixed ℝ)) (fixed ℤ)) _
                                    (fun i => (q4 i → ℝ) → ℤ) q6 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                    (Play I D) _ (fun i => q2 i × ((q4 i → ℝ) → ℤ)) q6 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                    (GermKit.U.standard Type) _ I _ q4 q6 q5 :); have q18 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (fun ρ d => (d, fun x => 0))
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty D) I) (Arr D (Play I D))
                                    (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q17 q16 :); (Transfer.doneBase q1 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
                                  exact Transfer.doneClose _ _ q23))

theorem Level.first (ok : OK c P) (i : Short c I) (d : Short c D)
    (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) :
    ∃ K, Nonempty (Level c V I D P ε K) := by
  obtain ⟨kn,km⟩ := headFactor_props ok i.bound pos low
  refine ⟨_,⟨⟨kn,km,⟨D,d.slim,blank⟩,⟨I,i.slim,seedRay c P⟩,
    _,ok.initial_room,ok.pose,?_⟩⟩⟩
  have := i.small; have := i.slim.ne; have := i.slim.finite
  have := d.small; have := d.slim.ne; have := d.slim.finite
  intro X Z r p h L _ F oak
  have e (j : D) : r.eval (blank j) = r.bare j := by
    unfold Rig.eval Rig.bare
    congr 1 <;> (first
                 | (suffices q0 : ∀ {D I : Type} (j : D), ((fun (d : D) => ((d, fun (x : I → ℝ) => OfNat.ofNat (nat_lit 0)) : D × ((I → ℝ) → ℤ))) j).1 = j from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q4 := GermKit.U.standard Type
                       let q10 := Arr (Arr I (fixed ℝ)) (fixed ℤ)
                       have q41 := fun (q19 : ShelfModel.Stage) => have q39 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q19 D q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q20
                         (@Transfer.Prog.models_empty q19) q21 :); have q37 := (fun (q22 : ShelfModel.Sample → Type) (q23 : Rep q19 I q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q22
                         (@Transfer.Prog.models_empty q19) q23 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q25 (@Transfer.tr_std q19 Type ℝ) :); have q27 := (Transfer.Prog.rep_readType _
                         (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Arr I (fixed ℝ)) _ (fun i => q22 i → ℝ) (@Transfer.Prog.models_empty q19) q27 :);
                         have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q28 (@Transfer.tr_std q19 Type ℤ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :);
                         have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => (q22 i → ℝ) → ℤ) q24 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :);
                         have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q20 i × ((q22 i → ℝ) → ℤ)) q24 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :);
                         have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q22 q24 q23 :); have q36 := (@Transfer.Prog.fits q19 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (fun ρ d =>
                         (d, fun x => 0)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) I) (Arr D (Play I D)) (fun i =>
                         ⟨⟨PUnit.unit, q20 i⟩, q22 i⟩) q35 q34 :); (Transfer.doneBase q19 _ q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q37 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) Type) q39 :)
                       have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 D q2) => have q54 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q53 := (fun (q7 : Reidx q1)
                         (q8 : (i : ShelfModel.Sample) → q2 (q7.run i)) (q9 : Rep q7.stage j q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
                         (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q6 q7) :); have q13 := (Transfer.Prog.models_push _
                         (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q12 (@Transfer.tr_std q7.stage Type ℝ) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _
                         (fun ρ => Type) q4 _ (Arr I (fixed ℝ)) _ (fun i => q5 (q7.run i) → ℝ) (@Transfer.Prog.models_empty q7.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q15
                         (@Transfer.tr_std q7.stage Type ℤ) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q10 _ (fun i => (q5
                         (q7.run i) → ℝ) → ℤ) q11 q17 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ q11 (Rep.reidx q6 q7)) :);
                         have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q2 (q7.run i) × ((q5 (q7.run i) → ℝ) → ℤ)) q11 (@Transfer.Prog.rep_readType _ _ _ _ _ q18) :);
                         have q44 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr D (Play I D)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) (Play I D)) blank (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, q2 (q7.run i) × ((q5 (q7.run i) → ℝ) → ℤ)⟩) (fun i d => (d, fun x => 0)) q43 q42 :);
                         have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D _ j _ q8 q44 q9 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D (Play I D) blank j) _ q45 :);
                         have q47 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj D q10) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q10) (ieval blank j) (fun i => ⟨⟨PUnit.unit, q2 (q7.run i)⟩, (q5 (q7.run i) → ℝ) → ℤ⟩) (fun i => (q8 i, fun x => 0)) q18 q46 :);
                         have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 D q10 (ieval blank j)) _ q47 :); have q49 := (Transfer.tr_eq _ _ (ifst (B := q10) (ieval blank j)) _ _ _ q48 q9 :); have q51 := (fun
                         (q50 : ShelfModel.Sample) => @q0 (q2 (q7.run q50)) (q5 (q7.run q50)) (q8 q50) :); (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q49 q51) :) :); (Transfer.discharge _ _ _ _ _ q3 q53 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q56 :)
                       exact Transfer.doneClose _ _ q58); rename_i qc5 qc4 qc3 qc2 qc1 _; clear I D first i d kn km qc5 qc4 qc3 qc2 qc1 this r L oak j; intro D I j)
                 | (suffices q0 : ∀ (capture : Type), ∀ {x34 : Type}, ∀ {x35 : Type}, ∀ (x36 : x35), ∀ (x37 : capture → x34 → ℝ), @Eq (capture → ℤ) (((fun d => (d, fun x => 0)) x36).2 ∘ x37) (fun (x38 : capture) => @OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0) from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q4 := GermKit.U.standard Type
                       let q16 := Arr I (fixed ℝ)
                       let q22 := Arr q16 (fixed ℤ)
                       let q23 : (NSA.Obj.El (Play I D)) := ieval blank j
                       have q57 := fun (q35 : ShelfModel.Stage) => have q55 := (fun (q36 : ShelfModel.Sample → Type) (q37 : Rep q35 D q36) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ q36
                         (@Transfer.Prog.models_empty q35) q37 :); have q53 := (fun (q38 : ShelfModel.Sample → Type) (q39 : Rep q35 I q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q38
                         (@Transfer.Prog.models_empty q35) q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q41 (@Transfer.tr_std q35 Type ℝ) :); have q43 := (Transfer.Prog.rep_readType _
                         (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q38 i → ℝ) (@Transfer.Prog.models_empty q35) q43 :); have q45 := (Transfer.Prog.models_push _
                         (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q44 (@Transfer.tr_std q35 Type ℤ) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                         Type) q4 _ q22 _ (fun i => (q38 i → ℝ) → ℤ) q40 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _
                         (fun i => q36 i × ((q38 i → ℝ) → ℤ)) q40 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q38 q40 q39 :);
                         have q52 := (@Transfer.Prog.fits q35 ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.1.2 × ((ρ.2 → ℝ) → ℤ)) (fun ρ d => (d, fun x => 0)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) I) (Arr D (Play I D)) (fun i => ⟨⟨PUnit.unit, q36 i⟩, q38 i⟩) q51 q50 :); (Transfer.doneBase q35 _ q52 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 1) Type) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 1) Type) q55 :)
                       have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 r.B q2) => have q78 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q76 := (fun
                         (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 D q7) => have q75 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q7 (q9.run i)) (q11 : Rep q9.stage j q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                         Type) q4 _ r.B _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q9.run i))
                         (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q6 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q13 (@Transfer.tr_std q9.stage Type ℝ) :);
                         have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q5 (q9.run i) → ℝ) q12 q15 :);
                         have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q74 := (fun (q19 : Reidx q9.stage) (q20 : (i : ShelfModel.Sample) → q2 (q9.run (q19.run i)) → q5 (q9.run (q19.run i)) → ℝ)
                         (q21 : Rep q19.stage r.y q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ r.B _ (fun i => q2 (q9.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q3 q9) q19) :);
                         have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q9.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q6 q9) q19) :);
                         have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℝ) _ (fun i => ℝ) q25 (@Transfer.tr_std q19.stage Type ℝ) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :);
                         have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q5 (q9.run (q19.run i)) → ℝ) q24 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q28
                         (@Transfer.tr_std q19.stage Type ℤ) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ D _ (fun i => q7 (q9.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
                         (Rep.reidx q8 q9) q19) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q16 _ (fun i => q5 (q9.run (q19.run i)) → ℝ) (@Transfer.Prog.models_empty q19.stage) q27 :);
                         have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed ℤ) _ (fun i => ℤ) q31 (@Transfer.tr_std q19.stage Type ℤ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :);
                         have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q22 _ (fun i => (q5 (q9.run (q19.run i)) → ℝ) → ℤ) q30 q33 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _
                         (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ q30 (Rep.reidx (Rep.reidx q6 q9) q19)) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Play I D) _ (fun i => q7 (q9.run (q19.run i)) × ((q5 (q9.run
                         (q19.run i)) → ℝ) → ℤ)) q30 (@Transfer.Prog.rep_readType _ _ _ _ _ q34) :); have q60 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr D (Play I D))
                         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) (Play I D)) blank (fun i => ⟨⟨PUnit.unit, q7 (q9.run (q19.run i))⟩, q7 (q9.run
                         (q19.run i)) × ((q5 (q9.run (q19.run i)) → ℝ) → ℤ)⟩) (fun i d => (d, fun x => 0)) q59 q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) D _ j _ (fun i => q10 (q19.run i)) q60
                         (Rep.reidx q11 q19) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 D (Play I D) blank j) _ q61 :); have q63 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                         (fun ρ => ρ.1.2 × ρ.2) (ProdObj D q22) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty D) q22) q23 (fun i => ⟨⟨PUnit.unit, q7
                         (q9.run (q19.run i))⟩, (q5 (q9.run (q19.run i)) → ℝ) → ℤ⟩) (fun i => (q10 (q19.run i), fun x => 0)) q34 q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 D q22 q23) _ q63 :);
                         have q65 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4
                         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty r.B) q16) (fixed ℤ)) (isnd q23) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run
                         (q19.run i))⟩, q5 (q9.run (q19.run i)) → ℝ⟩, ℤ⟩) (fun i => (q10 (q19.run i), fun x => 0).2) q29 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ρ.1.1.2) (Arr r.B q16) _ r.y _ q20 q65 q21 :);
                         have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@icomp._proof_1 r.B q16 (fixed ℤ) (isnd q23) r.y) _ q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@iconst._proof_1 (fixed ℤ) r.B 0) _
                         (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q24 (@Transfer.tr_std q19.stage Type ℤ)) (@Transfer.tr_std _ ℤ _)) :); have q69 := (Transfer.tr_eq _ _ (icomp (isnd q23) r.y)
                         (iconst r.B 0) _ _ q67 q68 :); have q72 := (fun (q70 : ShelfModel.Sample) => @q0 (q2 (q9.run (q19.run q70))) (q5 (q9.run (q19.run q70))) (q7 (q9.run (q19.run q70))) (q10 (q19.run q70)) (q20 q70) :);
                         (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q69 q72) :) :); (Transfer.discharge _ _ (Arr r.B q16) _ _ q18 q74 :) :); (Transfer.discharge _ _ _ _ _ q8 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _
                         (@Transfer.tr_std q1 (Type 1) Type) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q80 :)
                       exact Transfer.doneClose _ _ q82); rename_i qc5 qc4 qc3 qc2 qc1 _; clear I D first i d kn km qc5 qc4 qc3 qc2 qc1 this r L oak j; intro capture I D j capture)) <;> rfl
  simp only [Rig.mark,e]
  exact AlmostLE.of_le (dawn ok L oak.within pos)

theorem Beat.Stable.oak {u : Beat c V} {U : V.Sub} (h : u.Stable U) : u.Oak U.flag := by
  refine ⟨U.flag_within,?_⟩
  intro a t; rw [Sub.cut_flag]; split_ifs <;> simp [h a]

variable [c.Fast]

theorem Level.iter (l : Level c V I D P ε K) (ok : OK c P)
    (s : Supply c V) (n : ℕ) :
    Nonempty (Level c V I D P ε (factor c ^ n * K)) := by
  induction n with
  | zero => rw [pow_zero,one_mul]; exact ⟨l⟩
  | succ n ih => rw [pow_succ',mul_assoc]; exact ih.some.next ok s

omit [c.Fast] in
private theorem drop (kn : 0 ≤ K) (km : K ≼ₐ[c.d] 1)
    (ok : OK c P) (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) :
    ∃ n : ℕ, factor c ^ n * K * G.res P ≤ ε := by
  obtain ⟨p,s,_,r⟩ := factor_props c
  obtain ⟨a,b⟩ := ok.res
  obtain ⟨n,g⟩ : K * G.res P ≼ₐ[(factor c)⁻¹] ε := by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := (factor c)⁻¹
                                                       let q3 := K * Scale.res G P
                                                       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       have q5 := @Scale.instIsStrictOrderedRingR G
                                                       let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                                                       let q7 := Tropic.Step.two q6
                                                       let q8 := Tropic.Step.one q6
                                                       have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 (factor c)) (Iff.refl (¬Grow 2 1 (factor c))) s
                                                       let q10 := Scale.res G (hnatCast (Clock.q c))
                                                       have q11 := Tropic.Step.cmp_link q6 q10 q8 ε low (Tropic.Step.cmp_z _ _ _ _ q9)
                                                       let q12 := Tropic.Step.cost q6 q10
                                                       have q13 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) 1 q8 13 rfl rfl
                                                       have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
                                                       have q15 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) 5 K 13 rfl rfl
                                                       have q16 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) 6 (Scale.res G P) 13 rfl rfl
                                                       have q17 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) 4 q3 13 rfl rfl
                                                       have q19 := Tropic.Mag.ofUnit q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q14
                                                       have q27 := fun (q25 : Tropic.Good q6 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q25)
                                                       have q39 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) 0 q12 13 rfl rfl
                                                       have q40 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) 2 q10 13 rfl rfl
                                                       have q47 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) 3 ε 13 rfl rfl
                                                       have q48 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                         (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))))) 13 rfl rfl
                                                       have q50 := fun (q1 : ¬Grow q2 q3 ε) => have q18 := (Tropic.Mag.ofMul _ _ _ _ q15 _ _ q16 _ _ q17 (@Eq.refl (Scale.R G) q3) (Tropic.Step.cmp_z q6 q2 q3 ε q1) :);
                                                         have q20 := (Tropic.Mag.ofUnit q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) q2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                         (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q18 :); have q23 := (fun (q21 : Tropic.Good q6 false false K) =>
                                                         have q22 := (Tropic.Step.prod_left q6 K (Scale.res G P) q3 rfl q21 :); (Tropic.Step.cmp_z q6 q2 q3 ε q1 q22 :) :); have q33 := (fun (q31 : Tropic.Good q6 false false
                                                         (Scale.res G P)) => have q32 := (Tropic.Step.prod_right q6 K (Scale.res G P) q3 rfl q31 :); (Tropic.Step.cmp_z q6 q2 q3 ε q1 q32 :) :); have q38 := (fun
                                                         (q24 : Tropic.Cmp q6 q7 q12 q8) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q12 13 rfl rfl) _ _ q13 q24 q27 (Tropic.Mag.twoMark q6 q2) :);
                                                         have q29 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q12 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q19 _ q28) (@Tropic.checked q6 _ _ 13 rfl rfl) :);
                                                         have q30 := (Tropic.Mag.weak q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) q2 q10 K (Tropic.Pack.spot (Nat.pow 13 5)) q15 q8 (Tropic.Pack.spot
                                                         (Nat.pow 13 1)) q13 km q23 q29 :); have q34 := (Tropic.Mag.weak q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h =>
                                                                                                                                 q10)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h =>
                                                         Scale.res G P)) }) q2 q10 (Scale.res G P) (Tropic.Pack.spot (Nat.pow 13 6)) q16 q8 (Tropic.Pack.spot (Nat.pow 13 1)) q13 b q33 q29 :); have q35 := (Tropic.Mag.plus _ _ _ _
                                                         (@Tropic.Mag.weak q6 _ q2 q10 q8 _ q13 ε _ (@Tropic.spot_intro q6 _ 3 ε 13 rfl rfl) low (Tropic.Step.cmp_z _ _ _ _ q9) q29) _ q34 :); have q36 := (Tropic.Mag.plus _ _ _ _
                                                         (Tropic.Mag.plus _ _ _ _ q19 _ q20) _ (Tropic.Mag.plus _ _ _ _ q30 _ q35) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (@Tropic.spot_intro q6 _ 3 ε 13 rfl rfl) _ _ q17 q1 q11 _ q36 (@Tropic.checked q6 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :);
                                                         have q41 := (Tropic.Mag.weak _ _ _ q7 _ _ q39 _ _ q40 (Tropic.Step.cost_ub _ _ q38) q27 (Tropic.Mag.twoMark q6 q2) :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _
                                                         (@Tropic.Mag.weak q6 _ q2 q2 q10 _ q40 q8 _ q13 r (@Tropic.Step.cmp_link q6 q7 q12 q10 (Tropic.Step.cost_ub _ _ q38) q27) (@Tropic.Mag.rootMark q6 q2)) :);
                                                         have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q12 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q19 _ q42) (@Tropic.checked q6 _ _ 13 rfl rfl) :);
                                                         have q44 := (Tropic.Mag.weak q6 ({ base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q12) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 4
                                                         (Tropic.fork q6 3 (fun h => ε) fun h => q3) (Tropic.fork q6 5 (fun h => K) fun h => Scale.res G P)) }) q2 q10 K (Tropic.Pack.spot (Nat.pow 13 5)) q15 q8 (Tropic.Pack.spot
                                                         (Nat.pow 13 1)) q13 km q23 q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q6 _ q2 _ (@Tropic.Mag.weak q6 _ q2 q10 q8 _ q13 ε _
                                                         (@Tropic.spot_intro q6 _ 3 ε 13 rfl rfl) low (Tropic.Step.cmp_z _ _ _ _ q9) q43) _ (@Tropic.Mag.weak q6 _ q2 q10 _ _ q16 q8 _ q13 b q33 q43)) :); have q46 := (Tropic.Mag.plus _ _ _ _
                                                         (Tropic.Mag.plus _ _ _ _ q19 _ q20) _ q45 :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q47 _ _ q17 q1 q11 _ q46 q48 :); (Tropic.Mag.finish _ _ q49 :)
                                                       exact Classical.byContradiction q50)
  rw [abs_of_nonneg (mul_nonneg kn (by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Scale.instIsStrictOrderedRingR G
                                        let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                                        let q4 := Tropic.Step.one q3
                                        have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (Scale.res G P)) fun h =>
                                          Scale.res G P) }) 0 2 11 rfl rfl
                                        have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (Scale.res G P)) fun h =>
                                          Scale.res G P) }) 1 q4 11 rfl rfl
                                        have q8 := Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ (Tropic.Op.castRow q3 2)
                                        have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 2 (Scale.res G P))
                                        have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                        have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (Scale.res G P)) fun h =>
                                          Scale.res G P) }) 3 (Scale.res G P) 11 rfl rfl
                                        have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (Scale.res G P)) fun h =>
                                          Scale.res G P) }) 2 (Tropic.Op.sub q3 2 (Scale.res G P)) 11 rfl rfl
                                        have q14 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (Scale.res G P))) (Tropic.Op.leSub q3 2 (Scale.res G P)) a
                                        have q17 := fun (q1 : ¬0 ≤ Scale.res G P) => have q12 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q11 (Tropic.Step.sign_cover q3 (Scale.res G P) q1) :); have q15 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13 q14) :);
                                          (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => 2) fun h => q4) (Tropic.fork q3 2 (fun h => Tropic.Op.sub q3 2 (Scale.res G P)) fun h =>
                                             Scale.res G P) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 11 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                             (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 11 2))))) (Tropic.Lin.plus _ _ _ _ _ q10 _ q15) 1 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                        exact Classical.byContradiction q17))), abs_of_pos pos] at g
  refine ⟨n,?_⟩
  rw [mul_assoc, ← le_inv_mul_iff₀ (pow_pos p _), ←inv_pow]
  rwa [abs_of_pos (inv_pos.mpr p),max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    let q2 := (factor c)⁻¹
                                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    have q4 := @Scale.instIsStrictOrderedRingR G
                                                    let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                                    let q6 := Tropic.Step.two q5
                                                    let q7 := Tropic.Step.one q5
                                                    have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 (factor c)) (Iff.refl (¬Grow 2 1 (factor c))) s
                                                    have q9 := Tropic.Step.cmp_link q5 (Scale.res G (hnatCast (Clock.q c))) q7 (factor c) qi1 (Tropic.Step.cmp_z _ _ _ _ q8)
                                                    have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => factor c) fun h => q7) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => 2)
                                                      fun h => Tropic.Op.sub q5 2 q2)) }) 1 q7 11 rfl rfl
                                                    have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
                                                    have q12 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q6 _ q11) 2
                                                    have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q7 _ q10 1 2 (@Tropic.Op.castRow q5 2))) _
                                                      (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 2 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl)
                                                      (@Tropic.Op.subRow q5 _ q2)))
                                                    have q18 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => factor c) fun h => q7) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => 2)
                                                      fun h => Tropic.Op.sub q5 2 q2)) }) 4 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                                                    have q22 := Tropic.Lin.ofZero _ _ true q2 _ q14
                                                    have q24 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (factor c)
                                                    have q26 := fun (q23 : Tropic.Good q5 true true q2) => @Iff.mp (0 < factor c) (¬Tropic.Good q5 true true (factor c)) q24 p (@Iff.mp _ _ (@Tropic.Step.inv_good q5 _ q2 rfl _ _) q23)
                                                    have q31 := fun (q29 : Tropic.Good q5 false false q2) => Tropic.Step.cmp_link q5 (Scale.res G (hnatCast (Clock.q c))) q7 (factor c) qi1 (Tropic.Step.cmp_z _ _ _ _ q8) (@Iff.mp _ _
                                                      (@Tropic.Step.inv_good q5 _ q2 rfl _ _) q29)
                                                    have q34 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => factor c) fun h => q7) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => 2)
                                                      fun h => Tropic.Op.sub q5 2 q2)) }) 0 (factor c) 11 rfl rfl
                                                    have q35 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => factor c) fun h => q7) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => 2)
                                                      fun h => Tropic.Op.sub q5 2 q2)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                                                    have q37 := fun (q1 : ¬2 ≤ q2) => have q17 := (fun (q15 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 2 q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q2)
                                                      (@Tropic.Step.sign_cover q5 _ q15)) :); have q19 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q18 (Classical.byContradiction q17) :); have q28 := (fun (q13 : ¬Tropic.Cmp q5 q6 q2 q7) =>
                                                      have q20 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q13) 2 :);
                                                      have q21 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.spot (Nat.pow 11 4)) q19 :); (Tropic.Lin.finish q5
                                                      ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => factor c) fun h => q7) (Tropic.fork q5 2 (fun h => q2) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                                      Tropic.Op.sub q5 2 q2)) }) true q2 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q5 _ 2 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q21) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q26 :) :);
                                                      have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q2 11 rfl rfl) _ _ q10 (Classical.byContradiction q28) q31 (Tropic.Mag.rootMark q5 q6) :);
                                                      have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q6 _ (@Tropic.Mag.ofInv q5 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) q2 _
                                                      (@Tropic.spot_intro q5 _ 2 q2 11 rfl rfl) rfl q9)) _ q32 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q10 q8 q9 _ (Tropic.Mag.plus _ _ _ _ q12 _ q33) q35 :);
                                                      (Tropic.Mag.finish _ _ q36 :)
                                                    exact Classical.byContradiction q37))] at g

/-- One-entry trials whose mean restricted rank achieves the target
density (up to allowed losses) on every invariant cut. -/
theorem phase (ok : OK c P) (i : Short c I) (d : Short c D)
    (s : Supply c V) (pos : 0 < ε) (low : 1 ≼ₐ[c.d] ε) :
    ∃ T : Draw c (Play I D),
    ∀ {X Z : C.Obj} (r : Rig I D c X Z) {p h}, r.Laser P p h → Embeds X V →
    ∀ U : X.Sub, r.u.Stable U →
      G.res p * U.dim - ravg (fun t => ((r.eval (T.read t)).image U).dim) ≤ₐ[c.d] h + ε := by
  have en : 0 < ε/2 := by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have q3 := @Scale.instIsStrictOrderedRingR G
                           let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                           have q5 := Tropic.Op.flipMul q4 ε (Tropic.Op.inv q4 2) (ε / 2) (Tropic.Op.divRow q4 ε 2)
                           have q6 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                           have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => ε / 2) fun h => ε }) 0 (ε / 2) 7 rfl rfl
                           have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => ε / 2) fun h => ε }) 1 ε 7 rfl rfl
                           have q9 := Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q5 q6)
                           have q15 := @Iff.mp (0 < ε) (¬Tropic.Good q4 true true ε) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) ε) pos
                           have q16 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => ε / 2) fun h => ε }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)
                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) 2)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 7 1))) 1))) 7 rfl rfl
                           have q18 := fun (q1 : ¬0 < ε / 2) => have q11 := (fun (q10 : ¬Tropic.Good q4 true true (ε / 2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q10) :); have q12 := (Tropic.Lin.ofGood _ _ _ ε _ _ _ q7
                             (Classical.byContradiction q11) :); have q13 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q12 2 :); have q14 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.ofZero _ _ true ε _ q9) _ q13 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => ε / 2) fun h => ε }) true ε true (Tropic.Pack.spot (Nat.pow 7 1)) q8 (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1)))
                                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) 2)) q14 0 q16 q15 :)
                           exact Classical.byContradiction q18)
  have el : 1 ≼ₐ[c.d] (ε/2) := by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q3 := ε / 2
                                   have q5 := @Scale.instIsStrictOrderedRingR G
                                   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                                   let q7 := Tropic.Step.zero q6
                                   have q9 := fun (q4 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q7 q3) en (Tropic.Step.of_zero q6 q3 true q4)
                                   have q11 := Tropic.Op.flipMul q6 ε (Tropic.Op.inv q6 2) q3 (Tropic.Op.divRow q6 ε 2)
                                   have q12 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                   have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q3) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => ε) }) 0 q3 7 rfl rfl
                                   have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q3) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => ε) }) 2 ε 7 rfl rfl
                                   have q15 := Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q11 q12)
                                   have q18 := @Iff.mp (0 < ε) (¬Tropic.Good q6 true true ε) (Tropic.Op.ltNot q6 q7 ε) pos
                                   have q20 := fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) ε q3) => have q16 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q10) 2 :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ q15) _ q16 :);
                                     (Tropic.Lin.finish q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q3) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => ε) }) true ε true (Tropic.Pack.spot (Nat.pow 7 2))
                                        (@Tropic.spot_intro q6 _ 2 ε 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 7 2)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) 2)) q17 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q18 :)
                                   have q23 := fun (q21 : Tropic.Good q6 false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good q6 true true ε) (Tropic.Op.ltNot q6 q7 ε) pos (Tropic.Step.of_zero q6 ε true q21)
                                   have q24 := Tropic.Mag.twoMark q6 (Scale.res G (hnatCast (Clock.q c)))
                                   have q25 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q13 (Classical.byContradiction q20) q23 q24
                                   have q27 := Tropic.Mag.rootMark q6 (Scale.res G (hnatCast (Clock.q c)))
                                   have q28 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q3) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => ε) }) 1 (Tropic.Step.one q6) 7 rfl rfl
                                   have q30 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q3) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => ε) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                   have q32 := fun (q1 : ¬Grow (Clock.d c) 1 q3) => have q26 := (Tropic.Step.cmp_z q6 (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q6) q3 q1 :); have q29 := (Tropic.Mag.weak q6
                                     ({ base := 7, env := Tropic.fork q6 0 (fun h => q3) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => ε) }) (Scale.res G (hnatCast (Clock.q c))) (Scale.res G (hnatCast (Clock.q c)))
                                     (Tropic.Step.one q6) (Tropic.Pack.spot (Nat.pow 7 1)) q28 ε (Tropic.Pack.spot (Nat.pow 7 2)) q14 low q26 q27 :); have q31 := (Tropic.Mag.forceOut q6
                                     ({ base := 7, env := Tropic.fork q6 0 (fun h => q3) (Tropic.fork q6 1 (fun h => Tropic.Step.one q6) fun h => ε) }) (Scale.res G (hnatCast (Clock.q c))) (Scale.res G (hnatCast (Clock.q c))) q3
                                     (Tropic.Pack.spot (Nat.pow 7 0)) q13 (Tropic.Step.one q6) (Tropic.Pack.spot (Nat.pow 7 1)) q28 q1 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Mag.plus _ _ _ _ q29 _ q25) q30 :);
                                     (Tropic.Mag.finish _ _ q31 :)
                                   exact Classical.byContradiction q32)
  obtain ⟨_,⟨l⟩⟩ := Level.first (V:=V) ok i d en el
  obtain ⟨n,g⟩ := drop l.nn l.mod ok en el
  obtain ⟨w⟩ := l.iter ok s n
  refine ⟨w.T,?_⟩
  intro X Z r p h L embed U stable
  have oak := stable.oak
  have b := w.bound r L embed oak
  simp only [Rig.mark,Sub.tr_flag,fill_marker] at b
  apply b.trans; apply AlmostLE.of_le
  exact (add_le_add le_rfl (((mul_le_mul_of_nonneg_left
    ((r.effort_le _ oak.within).trans L.dim_x) w.nn)).trans g)).trans
      (le_of_eq (by ring))

end OAI.NumberTheory.EllipticRank.SAM
