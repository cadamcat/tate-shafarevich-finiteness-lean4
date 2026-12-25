-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Keyboard
public import OAI.NumberTheory.EllipticRank.SAM.Walls
public import OAI.NumberTheory.EllipticRank.SAM.Fill

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Keys
open scoped Clock
open Flag Mask

def delay (c : Clock G) (i : ℕˢ) := c.M - (i+1)
theorem delay_bound (c : Clock G) (i) : delay c i ≤ c.M := by (suffices q0 : ∀ (capture : ℕ), ∀ (x5 : ℕ), @LE.le ℕ _ (@HSub.hSub ℕ ℕ ℕ _ capture (@HAdd.hAdd ℕ ℕ ℕ _ x5 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) capture from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  have q6 := @instSubHy._proof_1 ℕ instSubNat (Clock.M c) (i + 1)
                                                                  have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 (Clock.M c) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    ℕ) (fixed ℕ) _ (Clock.M c) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q18 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : NSA.Rep q1 i q4) =>
                                                                    have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                    (fixed ℕ) _ 1 _ (fun i => 1) q8 (@Transfer.tr_std q1 ℕ 1) :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat i 1) _ q9 :);
                                                                    have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + 1) _ (fun i => q4 i + 1) q7 q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                                    (delay c i) _ (fun i => q2 i - (q4 i + 1)) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q11) :); have q13 := (Transfer.Prog.models_push _
                                                                    (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q2 q12 q3 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (fun
                                                                    (q15 : ShelfModel.Sample) => q0 (q2 q15) (q4 q15) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q1 Type ℕ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                                                                  exact Transfer.doneClose _ _ q22); clear i; intro capture i); omega

variable (c : Clock G) (X : C.Obj) {k : ℕˢ} [G.Small (HFin k)]

def note : HFin k ⟶ᵢ fixed ℕ := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin (delta% (delta% ρ.1).2) → ℕ) (fun ρ j => (delta% ρ.2) - (j.val + 1)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Clock.M c)) (Arr (HFin k) (fixed ℕ)) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 (Clock.M c) q2) => have q13 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : NSA.Rep q1 k q4) =>
                                       have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                       (Clock.M c) _ q2 q6 q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _
                                       (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q9
                                       (@Transfer.tr_std q1 Type ℕ) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
                                       Fin ρ.1.2 → ℕ) (fun ρ j => ρ.2 - (j.val + 1)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Clock.M c))
                                       (Arr (HFin k) (fixed ℕ)) (fun i => ⟨⟨PUnit.unit, q4 i⟩, q2 i⟩) q7 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q15 :)
                                     exact Transfer.doneClose _ _ q17))

omit [G.Small (HFin k)] in
@[simp] theorem note_eq (j : HFin k) : note c j = delay c (hval j) := by (suffices q0 : ∀ {x5 : ℕ}, ∀ (capture : ℕ), ∀ (x7 : Fin x5), @Eq ℕ ((fun j => capture - (j.val + 1)) x7) (@HSub.hSub ℕ ℕ ℕ _ capture (@HAdd.hAdd ℕ ℕ ℕ _ x7.val
                                                                            (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                             have q31 := fun (q15 : ShelfModel.Stage) => have q29 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : NSA.Rep q15 (Clock.M c) q16) => have q27 := (fun
                                                                               (q18 : ShelfModel.Sample → ℕ) (q19 : NSA.Rep q15 k q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q18
                                                                               (@Transfer.Prog.models_empty q15) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q16 q20 q17 :);
                                                                               have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                               (HFin k) _ (fun i => Fin (q18 i)) (@Transfer.Prog.models_empty q15) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                               (fixed ℕ) _ (fun i => ℕ) q23 (@Transfer.tr_std q15 Type ℕ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
                                                                               have q26 := (@Transfer.Prog.fits q15 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ j => ρ.2 - (j.val + 1)) (Transfer.Prog.push
                                                                               ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Clock.M c)) (Arr (HFin k) (fixed ℕ))
                                                                               (fun i => ⟨⟨PUnit.unit, q18 i⟩, q16 i⟩) q21 q25 :); (Transfer.doneBase q15 _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                               (@Transfer.tr_std q15 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q29 :)
                                                                             have q37 := @instSubHy._proof_1 ℕ instSubNat (Clock.M c) (hval j + 1)
                                                                             have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _
                                                                               (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q50 := (fun
                                                                               (q4 : ShelfModel.Sample → ℕ) (q5 : NSA.Rep q1 (Clock.M c) q4) => have q49 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Fin (q2 (q8.run i)))
                                                                               (q10 : NSA.Rep q8.stage j q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q8.run i))
                                                                               (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :);
                                                                               have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q8.run i)))
                                                                               (@Transfer.Prog.models_empty q8.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q13
                                                                               (@Transfer.tr_std q8.stage Type ℕ) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q4 (q8.run i)) q11
                                                                               (Rep.reidx q5 q8) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ q32 :); have q34 := (@Transfer.Prog.models_push q8.stage
                                                                               ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin k) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                               (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (fixed ℕ)) (note c) (fun i =>
                                                                               ⟨⟨PUnit.unit, Fin (q2 (q8.run i))⟩, ℕ⟩) (fun i j => q4 (q8.run i) - (j.val + 1)) q14 q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                                               (HFin k) _ j _ q9 q34 q10 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin k) (fixed ℕ) (note c) j) _ q35 :);
                                                                               have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q4 (q8.run i)) (@Transfer.Prog.models_empty q8.stage)
                                                                               (Rep.reidx q5 q8) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin k) _ j _ q9 q11 q10 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                               (@hval._proof_1 k j) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q9 i).val)
                                                                               (@Transfer.Prog.models_empty q8.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q41
                                                                               (@Transfer.tr_std q8.stage ℕ 1) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval j) 1) _ q42 :);
                                                                               have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j + 1) _ (fun i => (q9 i).val + 1) q38 q43 :); have q45 := (Transfer.tr_eq _ _ (ieval
                                                                               (note c) j) (delay c (hval j)) _ _ q36 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q44) :); have q47 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q8.run q46)) (q4
                                                                               (q8.run q46)) (q9 q46) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q45 q47) :) :); (Transfer.discharge _ _ (HFin k) _ _ q7 q49 :) :);
                                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q52 :)
                                                                             exact Transfer.doneClose _ _ q54); clear k note_eq j; intro k capture j); rfl
omit [G.Small (HFin k)] in
theorem note_bound (j : HFin k) : note c j ≤ c.M := by rw [note_eq]; exact delay_bound ..

def up : (Stage X k).Flag :=
  (board X).ink c.M (note c) (note_bound c) c.S (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                     let q8 := Tropic.Step.two q4
                                                     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 1 (Scale.v G) 7 rfl rfl
                                                     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 2 (Tropic.Step.cost q4 (Scale.v G)) 7 rfl rfl
                                                     have q11 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.M c)) (Scale.v G))
                                                     have q12 := Tropic.Mag.weak _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q11
                                                     have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q12
                                                     have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q13
                                                     have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                     have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.M c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.M_trigger G c))
                                                     have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                     have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q9 q16 q6 _ q14 q17
                                                     have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (hnatCast (Clock.M c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                     have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 3 (hnatCast (Clock.M c)) 7 rfl rfl
                                                     have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 4 (Tropic.Step.cost q4 (hnatCast (Clock.M c))) 7 rfl rfl
                                                     have q22 := Tropic.Mag.weak _ _ _ q8 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q4 (hnatCast (Clock.M c))) (Tropic.Step.cmp_z _ _ _ _ q19) q11
                                                     have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q22
                                                     have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q15)) _ q23
                                                     have q27 := fun (q1 : ¬Scale.Mod G (hnatCast (Clock.M c))) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q24
                                                       (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q25) :)
                                                     exact Classical.byContradiction q27)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                                have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _
                                                                                                  (@Clock.q_trigger G c))
                                                                                                let q8 := Tropic.Step.two q4
                                                                                                have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                     (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                                  (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 1 (Scale.v G) 7 rfl rfl
                                                                                                have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                      (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                                  (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 2 (Tropic.Step.cost q4 (Scale.v G)) 7 rfl rfl
                                                                                                have q11 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.S c)) (Scale.v G))
                                                                                                have q12 := Tropic.Mag.weak _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q11
                                                                                                have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _
                                                                                                  (@Tropic.Mag.rootMark q4 _))) _ q12
                                                                                                have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q13
                                                                                                have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                      (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                                  (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                                                                have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _
                                                                                                  (@Clock.S_trigger G c))
                                                                                                have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                   (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                                  (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 7 1))))))) 7 rfl rfl
                                                                                                have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q9 q16 q6 _ q14 q17
                                                                                                have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (hnatCast (Clock.S c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _
                                                                                                  (@Clock.S_trigger G c))
                                                                                                have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                      (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                                  (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 3 (hnatCast (Clock.S c)) 7 rfl rfl
                                                                                                have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                      (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                                  (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 4 (Tropic.Step.cost q4 (hnatCast (Clock.S c))) 7 rfl rfl
                                                                                                have q22 := Tropic.Mag.weak _ _ _ q8 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q4 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q19) q11
                                                                                                have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _
                                                                                                  (@Tropic.Mag.rootMark q4 _))) _ q22
                                                                                                have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q15)) _ q23
                                                                                                have q27 := fun (q1 : ¬Scale.Mod G (hnatCast (Clock.S c))) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _
                                                                                                  (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q24 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q25) :)
                                                                                                exact Classical.byContradiction q27))
def down : (Stage X k).Flag :=
  (board X).ink c.M (note c) (note_bound c) (- (c.S:ℝˢ)) (by (set_option backward.isDefEq.respectTransparency false in
                                                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                              have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                              have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                              let q8 := Tropic.Step.two q4
                                                              have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 1 (Scale.v G) 7 rfl rfl
                                                              have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 2 (Tropic.Step.cost q4
                                                                (Scale.v G)) 7 rfl rfl
                                                              have q11 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.M c)) (Scale.v G))
                                                              have q12 := Tropic.Mag.weak _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q11
                                                              have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q12
                                                              have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q13
                                                              have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                              have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.M c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.M_trigger G c))
                                                              have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                              have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q9 q16 q6 _ q14 q17
                                                              have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (hnatCast (Clock.M c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                              have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 3 (hnatCast (Clock.M c)) 7 rfl rfl
                                                              have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h =>
                                                                Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 4 (Tropic.Step.cost q4 (hnatCast
                                                                (Clock.M c))) 7 rfl rfl
                                                              have q22 := Tropic.Mag.weak _ _ _ q8 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q4 (hnatCast (Clock.M c))) (Tropic.Step.cmp_z _ _ _ _ q19) q11
                                                              have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q22
                                                              have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q15)) _ q23
                                                              have q27 := fun (q1 : ¬Scale.Mod G (hnatCast (Clock.M c))) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q24
                                                                (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q25) :)
                                                              exact Classical.byContradiction q27)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                         let q2 : (Hy ℝ) := -hnatCast (Clock.S c)
                                                                                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                         let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                         let q6 := Tropic.Step.one q5
                                                                                                         have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                                                                         have q9 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
                                                                                                                                              fun h => Tropic.Step.cost q5 (hnatCast (Clock.S c)))) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                                                                           (fun h => hnatCast (Clock.S c)) fun h => Scale.v G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                                                                           Tropic.Step.zero q5)) }) 0 q6 9 rfl rfl
                                                                                                         have q10 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) (hnatCast (Clock.S c))) _ (Tropic.Mag.ofOne _ _ _ q9)
                                                                                                         have q11 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
                                                                                                                                               fun h => Tropic.Step.cost q5 (hnatCast (Clock.S c)))) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                                                                           (fun h => hnatCast (Clock.S c)) fun h => Scale.v G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                                                                           Tropic.Step.zero q5)) }) 2 (Tropic.Step.cost q5 (hnatCast (Clock.S c))) 9 rfl rfl
                                                                                                         have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) (hnatCast (Clock.S c)))
                                                                                                         have q13 := Tropic.Mag.marked _ _ _ _ _ q11 (Tropic.Mag.rightMark _ _ _ _ q12)
                                                                                                         have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (hnatCast (Clock.S c)) q6) (@Iff.refl _) (@And.right _ _
                                                                                                           (@Clock.S_trigger G c))
                                                                                                         let q15 := Tropic.Step.two q5
                                                                                                         have q16 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
                                                                                                                                               fun h => Tropic.Step.cost q5 (hnatCast (Clock.S c)))) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                                                                           (fun h => hnatCast (Clock.S c)) fun h => Scale.v G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                                                                           Tropic.Step.zero q5)) }) 3 (hnatCast (Clock.S c)) 9 rfl rfl
                                                                                                         have q17 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) (hnatCast (Clock.S c)))
                                                                                                         have q18 := Tropic.Mag.weak _ _ _ q15 _ _ q16 _ _ q11 (Tropic.Step.cost_lb q5 (hnatCast (Clock.S c)))
                                                                                                           (Tropic.Step.cmp_z _ _ _ _ q14) q17
                                                                                                         have q20 := Tropic.Lin.ofZero _ _ false q2 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q2 _
                                                                                                           (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 _ 6 _ 9 rfl rfl) (@Tropic.Op.negRow q5 _)))
                                                                                                         have q21 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
                                                                                                                                               fun h => Tropic.Step.cost q5 (hnatCast (Clock.S c)))) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                                                                           (fun h => hnatCast (Clock.S c)) fun h => Scale.v G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                                                                           Tropic.Step.zero q5)) }) 6 (Tropic.Step.zero q5) 9 rfl rfl
                                                                                                         have q22 := Tropic.Lin.ofGood _ _ false q2 true _ _ q21 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
                                                                                                         have q28 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
                                                                                                                                               fun h => Tropic.Step.cost q5 (hnatCast (Clock.S c)))) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                                                                           (fun h => hnatCast (Clock.S c)) fun h => Scale.v G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                                                                           Tropic.Step.zero q5)) }) 1 q2 9 rfl rfl
                                                                                                         have q29 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
                                                                                                                                            fun h => Tropic.Step.cost q5 (hnatCast (Clock.S c)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                                                                                           hnatCast (Clock.S c)) fun h => Scale.v G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                                                                           Tropic.Step.zero q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                           (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                                                         have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (Clock.q c)) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                                                                         have q32 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
                                                                                                                                               fun h => Tropic.Step.cost q5 (hnatCast (Clock.S c)))) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                                                                           (fun h => hnatCast (Clock.S c)) fun h => Scale.v G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                                                                           Tropic.Step.zero q5)) }) 4 (Scale.v G) 9 rfl rfl
                                                                                                         have q33 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2)
                                                                                                                                               fun h => Tropic.Step.cost q5 (hnatCast (Clock.S c)))) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                                                                           (fun h => hnatCast (Clock.S c)) fun h => Scale.v G) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h =>
                                                                                                           Tropic.Step.zero q5)) }) 5 (Tropic.Step.cost q5 (Scale.v G)) 9 rfl rfl
                                                                                                         have q34 := Tropic.Mag.weak _ _ _ q15 _ _ q32 _ _ q33 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q31) q17
                                                                                                         have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl)
                                                                                                           (@Tropic.Mag.leftMark q5 _ _ _ q12)) _ q34
                                                                                                         have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                                           (@Clock.S_trigger G c))) q8 _ (Tropic.Mag.plus _ _ _ _ q10 _ q35) (@Tropic.checked q5 _ _ 9 rfl rfl)
                                                                                                         have q38 := fun (q1 : ¬Scale.Mod G q2) => have q25 := (fun (q19 : ¬Tropic.Cmp q5 q15 q2 (hnatCast (Clock.S c))) =>
                                                                                                           have q23 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q22 (Tropic.Pack.spot (Nat.pow 9 3))
                                                                                                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q19) :); (Tropic.Lin.finish q5
                                                                                                           ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5
                                                                                                                (hnatCast (Clock.S c)))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => hnatCast (Clock.S c)) fun h => Scale.v G)
                                                                                                           (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h => Tropic.Step.zero q5)) }) false q2 true (Tropic.Pack.spot
                                                                                                           (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))))
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.spot (Nat.pow 9 3))))
                                                                                                           (Tropic.Lin.plus _ _ _ _ _ q20 _ q23) 0 (@Tropic.checked q5 _ _ 9 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :);
                                                                                                           have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q16 (Classical.byContradiction q25)
                                                                                                           (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) q17 :); have q27 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q10 _ q13) _
                                                                                                           (Tropic.Mag.plus _ _ _ _ q18 _ q26) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q28 q1 q8 _ q27 q29 :);
                                                                                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q36) :)
                                                                                                         exact Classical.byContradiction q38))

theorem pitch : (board X).Paint (fun j : HFin k => (c.S:ℝˢ) * note c j) (up c X) :=
  (board X).paint_ink ..

theorem bass : (board X).Paint (fun j : HFin k => - (c.S:ℝˢ) * note c j) (down c X) :=
  (board X).paint_ink ..

theorem axis : Axis (up c X (k:=k)) (down c X) := (pitch c X).axis (bass c X) (by simp)

variable {X} (F : (Stage X k).Flag)

/-- Return on column axis, weights dropping by S per column
(for k < M). -/
def strum := ringBack (up c X) (down c X) F

theorem legal_strum : Legal (strum (k:=k) (X:=X) c) := by unfold strum; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_ringBack J) (legal_auto (Stage X k) J)) (legal_auto (up c X) J)) (legal_auto
                                                            (down c X) J)) ‹Plot x›

theorem improves (p) :
    F.moment ((board X).atSet p) ≤ (strum c F).moment ((board X).atSet p) := by
  rw [←pair_marker,←pair_marker]
  exact (pitch c X).improves (bass c X) (by simp) ((board X).paint_flag p) F

/-- Trace less initial moment on mask and returned moment on complement. -/
def cost (p) :=
  (strum c F).tr - (strum c F).moment ((board X).atSet (¬ₚp)) -
    F.moment ((board X).atSet p)

theorem cost_nonneg (p) : 0 ≤ cost c F p := by
  let s := board X (k:=k)
  have h := (strum c F).supermodular_moment (s.atSet p) (s.atSet (¬ₚp))
  rw [←s.cap (t:=IPred.emptyP) (by simp),s.empty,moment_bot,
      ←s.cup (t:=IPred.fullP) (by simp; grind),s.full,moment_top] at h
  unfold cost
  linarith only [h,improves c F p]

set_option maxHeartbeats 4000000 in
/-- Negligible cost on any prefix. Layer cake gives total prefix costs
controlled via the pairing rebate divided by S. -/
theorem cost_low (f : F.Within 0 1) (vol : (Stage X k).dim ≼ₐ[c.d] 1)
    (len : k < c.M) (j : Stop k) : cost c F (early j) ≤ₐ[c.d] 0 := by
  obtain ⟨t,et⟩ : ∃ t : HFin c.M, wall (note c) (hval t + 1) = early j := by
    (suffices q0 : ∀ {x13 : ℕ}, ∀ (capture : ℕ), (x13 < capture) → ∀ (x16 : @Fin (@HAdd.hAdd ℕ ℕ ℕ _ x13 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), @Exists (Fin capture) (fun (t : Fin capture) => @Eq (Fin x13 → Prop) (fun (a : Fin x13) =>
       @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ t.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) ((fun j => capture - (j.val + 1)) a)) (fun a => a.val < x16.val)) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q51 := fun (q35 : ShelfModel.Stage) => have q49 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : NSA.Rep q35 (Clock.M c) q36) => have q47 := (fun (q38 : ShelfModel.Sample → ℕ) (q39 : NSA.Rep q35 k q38) =>
          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q38 (@Transfer.Prog.models_empty q35) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q36 q40 q37 :);
          have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q38 i))
          (@Transfer.Prog.models_empty q35) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q43 (@Transfer.tr_std q35 Type ℕ) :);
          have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (@Transfer.Prog.fits q35 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Fin ρ.1.2 → ℕ) (fun ρ j => ρ.2 - (j.val + 1)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty k) (Clock.M c)) (Arr (HFin k) (fixed ℕ)) (fun i => ⟨⟨PUnit.unit, q38 i⟩, q36 i⟩) q41 q45 :);
          (Transfer.doneBase q35 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℕ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℕ) q49 :)
        have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 k q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q64 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : NSA.Rep q1 (Clock.M c) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ q4 q6 q5 :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q7 :); have q63 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i))
          (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat k 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (k + 1) _ (fun i => q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :);
          have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :); have q62 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Fin (q2 (q9.run (q16.run i)) + 1)) (q18 : NSA.Rep q16.stage j q17) =>
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q4 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q5 q9) q16) :);
          have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q57 := (fun (q21 : NSA.Obj.El (HFin (Clock.M c))) (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → Fin (q4 (q9.run (q16.run (q22.run i)))))
          (q24 : NSA.Rep q22.stage q21 q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run (q16.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q9) q16) q22) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q2 (q9.run
          (q16.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Clock.M c) _ (fun i => q4 (q9.run (q16.run (q22.run i))))
          (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q22) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin (Clock.M c)) _ q21 _ q23 q28 q24 :);
          have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 (Clock.M c) q21) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q21) _ (fun i => (q23 i).val)
          (@Transfer.Prog.models_empty q22.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q31 (@Transfer.tr_std q22.stage ℕ 1) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℕ instAddNat (hval q21) 1) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q21 + 1) _ (fun i => (q23 i).val + 1) q27 q33 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q51) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q25 (Rep.reidx (Rep.reidx (Rep.reidx q5 q9) q16) q22)) :); have q53 := (@Transfer.Prog.models_push q22.stage ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ =>
          ρ.1.2 → ℕ) (Arr (HFin k) (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) (hval q21 + 1)) (note c)
          (fun i => ⟨⟨PUnit.unit, Fin (q2 (q9.run (q16.run (q22.run i))))⟩, (q23 i).val + 1⟩) (fun i j => q4 (q9.run (q16.run (q22.run i))) - (j.val + 1)) q34 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@wall._proof_1 (HFin k)
          (note c) (hval q21 + 1)) _ q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@early._proof_1 k j) _ (@Transfer.Prog.models_push _ _ _ _ _ j _ _ q25 (@Rep.reidx _ _ _ j q17 q18 q22)) :); (Transfer.tr_eq _ _ (wall (note c)
          (hval q21 + 1)) (early j) _ _ q54 q55 :) :); have q58 := (Transfer.tr_ex (HFin (Clock.M c)) _ (fun t => wall (note c) (hval t + 1) = early j) (fun (i : ShelfModel.Sample) (t : Fin (q4 (q9.run (q16.run i)))) => (fun (a : Fin (q2
          (q9.run (q16.run i)))) => t.val + OfNat.ofNat (nat_lit 1) ≤ q4 (q9.run (q16.run i)) - (a.val + OfNat.ofNat (nat_lit 1))) = fun (a : Fin (q2 (q9.run (q16.run i)))) => a.val < (q17 i).val) q20 q57 :); have q60 := (fun
          (q59 : ShelfModel.Sample) => q0 _ (q10 (q16.run q59)) (q17 q59) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q58 q60) :) :); (Transfer.discharge _ _ (Stop k) _ _ q15 q62 :) :);
          (Transfer.dischargeProof _ _ _ len _ q8 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q66 :)
        exact Transfer.doneClose _ _ q68); rename_i qc0; clear k qc0 F cost_low f vol len j; intro k capture len j)
    refine ⟨⟨capture-j.val-1, by omega⟩,?_⟩
    funext; exact propext (by dsimp; omega)
  have : G.Small (HFin c.M) := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                     have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                     let q8 := Tropic.Step.two q4
                                                     have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 1 (Scale.v G) 7 rfl rfl
                                                     have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 2 (Tropic.Step.cost q4 (Scale.v G)) 7 rfl rfl
                                                     have q11 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.M c)) (Scale.v G))
                                                     have q12 := Tropic.Mag.weak _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q11
                                                     have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q12
                                                     have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q13
                                                     have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                     have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.M c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.M_trigger G c))
                                                     have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                     have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q9 q16 q6 _ q14 q17
                                                     have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (hnatCast (Clock.M c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Clock.M_trigger G c))
                                                     have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 3 (hnatCast (Clock.M c)) 7 rfl rfl
                                                     have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4
                                                       (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.M c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.M c)))) }) 4 (Tropic.Step.cost q4 (hnatCast (Clock.M c))) 7 rfl rfl
                                                     have q22 := Tropic.Mag.weak _ _ _ q8 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q4 (hnatCast (Clock.M c))) (Tropic.Step.cmp_z _ _ _ _ q19) q11
                                                     have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ (@Tropic.Mag.rootMark q4 _))) _ q22
                                                     have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q15)) _ q23
                                                     have q27 := fun (q1 : ¬Scale.Mod G (hnatCast (Clock.M c))) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q24
                                                       (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q25) :)
                                                     exact Classical.byContradiction q27))
  have s := Scale.single_le_sum (f:=fun t : HFin c.M => cost c F (wall (note c) (hval t+1)))
    (by unfold cost; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (tr (strum c F)) J)) (Plot.app (Plot.app (Plot.app (legal_moment J) (legal_auto
          (Stage X k) J)) (legal_auto (strum c F) J)) (Plot.app ((board X).legal_atSet J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ a => ¬ρ.2 a) (Transfer.Prog.plot_push
          ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) J) (Transfer.Prog.plot_read
          ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ) (Transfer.Prog.plot_push
          ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
          (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2)
          (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.M c)) J) ‹Plot x›))) (legal_auto 1 J))))
          (legal_auto (note c) J))))))))) (Plot.app (Plot.app (Plot.app (legal_moment J) (legal_auto (Stage X k) J)) (legal_auto F J)) (Plot.app ((board X).legal_atSet J) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ =>
      ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
      (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.M c)) J) ‹Plot x›))) (legal_auto 1 J)))) (legal_auto
      (note c) J)))))) (fun t => cost_nonneg ..) t
  rw [et] at s
  have b : G.res c.S * cost c F (early j) ≤
      - F.pair (up c X) - (strum c F).pair (down c X) := by
    apply (mul_le_mul_of_nonneg_left s (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Hy ℝ) := hnatCast (Clock.S c)
                                            let q3 := Scale.res G q2
                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                            let q7 := Tropic.Step.one q6
                                            let q9 := Scale.R.val q3
                                            have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast (Clock.q c)) (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                            let q14 := Tropic.Step.two q6
                                            let q15 := q2 - q9
                                            have q16 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q2) fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q9)) }) 4 (Scale.v G) 9 rfl rfl
                                            have q17 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q2) fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q9)) }) 5 (Tropic.Step.cost q6 (Scale.v G)) 9 rfl rfl
                                            have q18 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q2 (Scale.v G))
                                            have q19 := Tropic.Mag.weak _ _ _ q14 _ _ q16 _ _ q17 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q13) q18
                                            have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ q2 _ (@Tropic.Mag.rootMark q6 _))) _ q19
                                            have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 9 rfl rfl))) _ q20
                                            have q22 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q2) fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q9)) }) 1 q7 9 rfl rfl
                                            have q23 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
                                            have q24 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q2) fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q9)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                            have q26 := @Iff.mp _ (¬Tropic.Cmp q6 (hnatCast (Clock.q c)) q2 q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
                                            have q27 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q2) fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q9)) }) 3 q2 9 rfl rfl
                                            have q28 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q2) fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q9)) }) 2 (Tropic.Step.cost q6 q2) 9 rfl rfl
                                            have q29 := Tropic.Mag.weak _ _ _ q14 _ _ q27 _ _ q28 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q26) q18
                                            have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q2 _ (@Tropic.spot_intro q6 _ 2 _ 9 rfl rfl) (@Tropic.Mag.leftMark q6 _ q2 _ (@Tropic.Mag.rootMark q6 _))) _ q29
                                            have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q22)) _ q30
                                            have q40 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 4
                                              (Tropic.fork q6 3 (fun h => q2) fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q9)) }) 6 q9 9 rfl rfl
                                            have q46 := fun (q44 : Tropic.Good q6 true true q2) => have q45 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast (Clock.S c)) q44 :); (Tropic.Step.cmp_z _ _ _ _ q26 q45 :)
                                            have q51 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q22))
                                            have q52 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ q28
                                            have q54 := Tropic.Mag.ofUnit _ _ (hnatCast (Clock.q c)) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q22))
                                            have q55 := Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q26)
                                            have q66 := fun (q1 : ¬0 ≤ q3) => have q11 := (fun (q8 : Tropic.Good q6 false false q9) => have q10 := (@Iff.mpr _ (Tropic.Good q6 true false q9) (@RTrop.le G 0 q3)
                                              (Tropic.Step.of_zero q6 q9 false q8) :); (q1 q10 :) :); have q12 := (Tropic.Step.cmp_link q6 (Scale.v G) q9 q7 (@Scale.R.mod G q3) q11 :);
                                              have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q16 q23 q12 _ q21 q24 :); have q34 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _
                                              (@Tropic.spot_intro q6 _ 3 q2 9 rfl rfl) q4 q12 _ q31 (@Tropic.checked q6 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q32) :) :); have q35 := (Tropic.Op.impApp _ _
                                              (@Scale.res_approx G q2) (Classical.byContradiction q34) :); have q36 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q35 :); have q39 := (fun
                                              (q38 : Tropic.Good q6 true false q9) => q1 (@Iff.mpr _ _ (@RTrop.le G 0 q3) q38) :); have q41 := (Tropic.Lin.ofGood _ _ true q2 true _ _ q40 (Tropic.Step.sign_cover _ _ q39) :); have q48 := (fun
                                              (q37 : ¬Tropic.Promo q6 true q2 q15) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))
                                              (@Tropic.Lin.ofNotPromo q6 _ q2 _ q15 _ (@Tropic.spot_intro q6 _ 0 q15 9 rfl rfl) q37) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q2 _ (@Tropic.Lin.radd q6 _ q15 _
                                              (@Tropic.spot_intro q6 _ 0 q15 9 rfl rfl) q9 _ (@Tropic.spot_intro q6 _ 6 q9 9 rfl rfl) q2 _ q27 (@Tropic.Op.subRow q6 q2 q9))) _ q42 :); (Tropic.Lin.finish q6
                                              ({ base := 9, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q15) (Tropic.fork q6 1 (fun h => q7) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q2)
                                              fun h => Scale.v G) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 (Scale.v G)) fun h => q9)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 3)) q27 (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q43 0 (@Tropic.checked q6 _ _ 9 rfl rfl) q46 :) :); have q49 := (Tropic.Step.promo_cmp _ _ _ _
                                              (Classical.byContradiction q48) :); have q50 := (Tropic.Step.cmp_link _ q14 _ _ q49 (Tropic.Step.cmp_z _ _ _ _ q26) :); have q61 := (fun (q53 : Tropic.Cmp q6 q14 (Tropic.Step.cost q6 q2) q7) =>
                                              have q56 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ q22 q53 q55 (Tropic.Mag.twoMark q6 (hnatCast (Clock.q c))) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _ q28 _
                                              (Tropic.Mag.plus _ _ _ _ q54 _ q56) (@Tropic.checked q6 _ _ 9 rfl rfl) :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q28 q57) _
                                              (@Tropic.Mag.weak q6 _ _ q14 q2 _ q27 _ _ q28 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q6 (hnatCast (Clock.q c)))) :); have q59 := (Tropic.Mag.plus _ _ _ _
                                              (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q22)) _ q58 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q22 _ _ q27 q26 q12 _ q59 (@Tropic.checked q6 _ _ 9 rfl rfl) :);
                                              (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Mag.weak _ _ _ q14 _ _ q28 _ _ q27 (Tropic.Step.cost_ub _ _ q61) q55 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                              have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.weak q6 _ _ q14 q2 _ q27 q15 _ (@Tropic.spot_intro q6 _ 0 q15 9 rfl rfl) q49 (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q6
                                              (Scale.v G))) :); have q64 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q52) _ q63 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _
                                              (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q36 q50 _ q64 (@Tropic.checked q6 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :)
                                            exact Classical.byContradiction q66))).trans
    rw [(pitch c X).rise F _ _ (note_bound c) (by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast (Clock.S c)))) => q1 (trop_hnatCast (Clock.S c))
                                                   exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                             let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                             have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                             have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                                                             let q8 := Tropic.Step.two q4
                                                                                             have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                  (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c))
                                                                                               fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 1 (Scale.v G) 7 rfl rfl
                                                                                             have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                   (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                               (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 2 (Tropic.Step.cost q4 (Scale.v G)) 7 rfl rfl
                                                                                             have q11 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.S c)) (Scale.v G))
                                                                                             have q12 := Tropic.Mag.weak _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q11
                                                                                             have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _
                                                                                               (@Tropic.Mag.rootMark q4 _))) _ q12
                                                                                             have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q13
                                                                                             have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                   (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                               (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                                                             have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
                                                                                             have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c))
                                                                                               fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                                             have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q9 q16 q6 _ q14 q17
                                                                                             have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (hnatCast (Clock.S c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _
                                                                                               (@Clock.S_trigger G c))
                                                                                             have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                   (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                               (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 3 (hnatCast (Clock.S c)) 7 rfl rfl
                                                                                             have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                   (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast
                                                                                               (Clock.S c)) fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 4 (Tropic.Step.cost q4 (hnatCast (Clock.S c))) 7 rfl rfl
                                                                                             have q22 := Tropic.Mag.weak _ _ _ q8 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q4 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q19) q11
                                                                                             have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _
                                                                                               (@Tropic.Mag.rootMark q4 _))) _ q22
                                                                                             have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q15)) _ q23
                                                                                             have q27 := fun (q1 : ¬Scale.Mod G (hnatCast (Clock.S c))) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _
                                                                                               (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q24 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q25) :)
                                                                                             exact Classical.byContradiction q27)),
      (bass c X).fall _ _ _ (note_bound c) (by (set_option backward.isDefEq.respectTransparency false in
                                                have q2 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast (Clock.S c)))) => q1 (trop_hnatCast (Clock.S c))
                                                exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                          have q6 := fun (q2 : Tropic.Good q4 false false (Tropic.Step.one q4)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                                                                          have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.q_trigger G c))
                                                                                          let q8 := Tropic.Step.two q4
                                                                                          have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                               (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c))
                                                                                            fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 1 (Scale.v G) 7 rfl rfl
                                                                                          have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c))
                                                                                            fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 2 (Tropic.Step.cost q4 (Scale.v G)) 7 rfl rfl
                                                                                          have q11 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (hnatCast (Clock.S c)) (Scale.v G))
                                                                                          have q12 := Tropic.Mag.weak _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Step.cost_lb q4 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q7) q11
                                                                                          have q13 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _
                                                                                            (@Tropic.Mag.rootMark q4 _))) _ q12
                                                                                          have q14 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 _ 7 rfl rfl))) _ q13
                                                                                          have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c))
                                                                                            fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                                                                                          have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.S c)) (Scale.v G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
                                                                                          have q17 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                             (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c))
                                                                                            fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 7 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))))) 7 rfl rfl
                                                                                          have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q9 q16 q6 _ q14 q17
                                                                                          have q19 := @Iff.mp _ (¬Tropic.Cmp q4 (hnatCast (Clock.q c)) (hnatCast (Clock.S c)) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _
                                                                                            (@Clock.S_trigger G c))
                                                                                          have q20 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c))
                                                                                            fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 3 (hnatCast (Clock.S c)) 7 rfl rfl
                                                                                          have q21 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Scale.v G)
                                                                                                                                (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (Scale.v G)) (Tropic.fork q4 3 (fun h => hnatCast (Clock.S c))
                                                                                            fun h => Tropic.Step.cost q4 (hnatCast (Clock.S c)))) }) 4 (Tropic.Step.cost q4 (hnatCast (Clock.S c))) 7 rfl rfl
                                                                                          have q22 := Tropic.Mag.weak _ _ _ q8 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q4 (hnatCast (Clock.S c))) (Tropic.Step.cmp_z _ _ _ _ q19) q11
                                                                                          have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _
                                                                                            (@Tropic.Mag.rootMark q4 _))) _ q22
                                                                                          have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q15)) _ q23
                                                                                          have q27 := fun (q1 : ¬Scale.Mod G (hnatCast (Clock.S c))) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _
                                                                                            (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) q1 q6 _ q24 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                                                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q25) :)
                                                                                          exact Classical.byContradiction q27))]
    unfold cost
    (suffices q0 : ∀ (i : NSA.Obj.El (HFin (Clock.M c))), Scale.res G (hnatCast (Clock.S c)) * (tr (strum c F) - moment (strum c F) ((board X).atSet (inv (wall (note c) (hval i + 1)))) - moment F ((board X).atSet (wall (note c)
       (hval i + 1)))) ≤ -(Scale.res G (hnatCast (Clock.S c)) * moment F ((board X).atSet (wall (note c) (hval i + 1)))) - Scale.res G (hnatCast (Clock.S c)) * (moment (strum c F) ((board X).atSet (inv (wall (note c) (hval i + 1)))) - tr
       (strum c F)) from (by
        rename_i qi1
        set_option backward.isDefEq.respectTransparency false in
        let q3 := HFin (Clock.M c)
        let q5 := Stage X k
        have q14 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
        let q15 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HFin k)
        have q25 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
        let q26 := Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Clock.M c)
        have q41 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (tr (strum c F)) q1 :); have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q5 q1 :);
          have q8 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C q5) (strum c F) q1 :); have q9 := (Plot.app (Plot.app (@legal_moment G kx C q1) q7) q8 :); have q10 := (@Screen.legal_atSet G kx C (HFin k) q5 (board X) q1 :);
          have q13 := (fun (q11 : NSA.Obj.El q1.obj) => @inv._proof_1 (HFin k) (wall (note c) (hval (q2 q11) + 1)) :); have q18 := (fun (q16 : NSA.Obj.El q1.obj) => @wall._proof_1 (HFin k) (note c) (hval (q2 q16) + 1) :); have q21 := (fun
          (q19 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q19)) 1 :); have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q24 := (fun (q23 : NSA.Obj.El q1.obj) =>
          @hval._proof_1 (Clock.M c) (q2 q23) :); have q27 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q25 q26 q1) q4 :); have q28 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q22
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q27) :); have q29 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q1 :); have q30 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q28 q29) :);
          have q31 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ q14 q15 q1) q30 :); have q32 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr (HFin k) (fixed ℕ))) (note c) q1 :); have q33 := (Transfer.Prog.plot_push _
          (fun ρ => ρ.1.2 → ℕ) q31 q32 :); have q34 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => wall (note c) (hval (q2 i) + 1)) (@legal_auto _ _ _ q14 q15 q1) (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q33) :);
          have q35 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun i => inv (wall (note c) (hval (q2 i) + 1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q34) :); have q36 := (Plot.app (Plot.app (@Scale.legal_sub G q1) q6) (Plot.app q9 q35) :);
          have q37 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C q5) F q1 :); have q38 := (Plot.app (Plot.app (@legal_moment G kx C q1) q7) q37 :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun i => wall (note c) (hval (q2 i) + 1))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q33) :); (Plot.app (Plot.app (@Scale.legal_sub G q1) q36) (Plot.app q38 q39) :)
        let q42 : (Space.{1}) := Space.witness (internalSpace Dyn)
        have q43 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q42 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => tr (strum c F) - moment (strum c F) ((board X).atSet
          (inv (wall (note c) (hval i + 1)))) - moment F ((board X).atSet (wall (note c) (hval i + 1)))) q41
        have q44 := @Scale.small_hFinite _ _ this
        let q45 := HMeasure.count (HFinset.univ q3)
        have q46 := @testable_sub _ (HFinset.pred (HFinset.univ q3)) (@Scale.Small.testable _ _ this)
        have q47 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q46
        have q48 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ this)
        have q49 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q45) (fun i => tr (strum c F) - moment (strum c F) ((board X).atSet (inv (wall (note c) (hval i + 1)))) - moment F ((board X).atSet
          (wall (note c) (hval i + 1)))) q43
        let q50 := Scale.res G (hnatCast (Clock.S c))
        have q75 := fun (q51 : Probe) (q52 : NSA.Obj.El q51.obj → NSA.Obj.El q3) (q53 : Plot q52) => have q54 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q5 q51 :); have q55 := (@legal_auto _ _ _
          (@Flag.instAllLegal G kx C q5) F q51 :); have q56 := (Plot.app (Plot.app (@legal_moment G kx C q51) q54) q55 :); have q57 := (@Screen.legal_atSet G kx C (HFin k) q5 (board X) q51 :); have q60 := (fun (q58 : NSA.Obj.El q51.obj) =>
          @wall._proof_1 (HFin k) (note c) (hval (q52 q58) + 1) :); have q63 := (fun (q61 : NSA.Obj.El q51.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q52 q61)) 1 :); have q64 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
          (Option Unit))) Transfer.Prog.empty q51 :); have q66 := (fun (q65 : NSA.Obj.El q51.obj) => @hval._proof_1 (Clock.M c) (q52 q65) :); have q67 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q25 q26 q51) q53 :);
          have q68 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q52 i)) q64 (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q67) :); have q69 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q51 :);
          have q70 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q68 q69) :); have q71 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ q14 q15 q51) q70 :); have q72 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (Arr (HFin k) (fixed ℕ))) (note c) q51 :); have q73 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 → ℕ) q71 q72 :); have q74 := (@Plot.app _ _ _ _ _ _ _ _ q57 (fun i => wall (note c) (hval (q52 i) + 1))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q73) :); (Plot.app q56 q74 :)
        have q76 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q42 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => moment F ((board X).atSet (wall (note c)
          (hval i + 1)))) q75
        have q77 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q45) (fun i => moment F ((board X).atSet (wall (note c) (hval i + 1)))) q76
        have q108 := fun (q78 : Probe) (q79 : NSA.Obj.El q78.obj → NSA.Obj.El q3) (q80 : Plot q79) => have q81 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) q5 q78 :); have q82 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C q5)
          (strum c F) q78 :); have q83 := (Plot.app (Plot.app (@legal_moment G kx C q78) q81) q82 :); have q84 := (@Screen.legal_atSet G kx C (HFin k) q5 (board X) q78 :); have q87 := (fun (q85 : NSA.Obj.El q78.obj) => @inv._proof_1
          (HFin k) (wall (note c) (hval (q79 q85) + 1)) :); have q90 := (fun (q88 : NSA.Obj.El q78.obj) => @wall._proof_1 (HFin k) (note c) (hval (q79 q88) + 1) :); have q93 := (fun (q91 : NSA.Obj.El q78.obj) =>
          @instAddHy._proof_1 ℕ instAddNat (hval (q79 q91)) 1 :); have q94 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q78 :); have q96 := (fun (q95 : NSA.Obj.El q78.obj) => @hval._proof_1
          (Clock.M c) (q79 q95) :); have q97 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) (@legal_auto _ _ _ q25 q26 q78) q80 :); have q98 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q79 i)) q94
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q96 q97) :); have q99 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q78 :); have q100 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q93 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q98 q99) :);
          have q101 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ q14 q15 q78) q100 :); have q102 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr (HFin k) (fixed ℕ))) (note c) q78 :); have q103 := (Transfer.Prog.plot_push _
          (fun ρ => ρ.1.2 → ℕ) q101 q102 :); have q104 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.2 → Prop) _ _ (fun i => wall (note c) (hval (q79 i) + 1)) (@legal_auto _ _ _ q14 q15 q78)
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q90 q103) :); have q105 := (@Plot.app _ _ _ _ _ _ _ _ q84 (fun i => inv (wall (note c) (hval (q79 i) + 1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q87 q104) :); have q106 := (Plot.app
          (@Scale.legal_sub G q78) (Plot.app q83 q105) :); have q107 := (@legal_auto _ _ _ (Scale.instAllLegalR G) (tr (strum c F)) q78 :); (Plot.app q106 q107 :)
        have q109 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q42 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => moment (strum c F) ((board X).atSet (inv (wall (note c)
          (hval i + 1)))) - tr (strum c F)) q108
        have q110 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q45) (fun i => moment (strum c F) ((board X).atSet (inv (wall (note c) (hval i + 1)))) - tr (strum c F)) q109
        have q111 := Sums.sub _ (Sums.neg _ (Sums.mul_left _ q50 q77)) (Sums.mul_left _ q50 q110)
        have q112 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q47 q48 _ (@instSupportCount q3 (HFinset.univ q3))
        have q113 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe Scale.sum false) _ _ _ _ (Sums.mul_left _ q50 q49) q111 True.intro q0)); intro; apply le_of_eq; ring
  have l : G.res c.S * cost c F (early j) ≤ (Stage X k).dim / 2 :=
    b.trans (by
      unfold strum
      linarith only [(axis c X).rebate F,norm_unit f,
        sq_nonneg (ringBack (up c X) (down c X) F).norm])
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := cost c F (early j)
   let q3 : (Hy ℝ) := hnatCast (Clock.S c)
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q11 := fun (q9 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q9)
   have q12 := Tropic.Step.cmp_link q6 (Scale.v G) 2 q7 (@Scale.R.mod G 2) q11
   have q13 := @Iff.mp _ (¬Tropic.Cmp q6 q3 (Scale.v G) q7) (@Iff.refl _) (@And.left _ _ (@Clock.S_trigger G c))
   let q14 := Tropic.Step.two q6
   let q15 := Scale.R.val (Scale.res G q3)
   let q16 := q3 - q15
   let q17 := Scale.R.val q2
   let q18 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (q2 - 0)) (@Scale.R.val G 0)
   let q19 := @Tropic.Op.sub q6 q18 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q17 (@Scale.R.val G 0))
   let q20 := Tropic.Op.sub q6 q18 (Tropic.Step.zero q6)
   let q21 := q15 * q17
   let q22 : (Hy ℝ) := hnatCast (Clock.q c)
   let q23 := Scale.R.val (Scale.res G q22)
   let q24 := Tropic.Step.cost q6 q23
   let q25 := q22 - q23
   let q26 := @Tropic.Basis.mk q6 (nat_lit 17) (@Tropic.fork q6 (nat_lit 10) (@Tropic.fork q6 (nat_lit 4) (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 3
     (fun h => q3) fun h => Scale.v G))) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 5) (fun h => Tropic.Step.cost q6 (Scale.v G)) (@Tropic.fork q6 (nat_lit 6) (fun h => q15) (fun (h : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q17 (@Scale.R.val G 0)))) (Tropic.fork q6 8 (fun h => Tropic.Step.zero q6) (Tropic.fork q6 9 (fun h => q17) fun h => q19)))) (@Tropic.fork q6 (nat_lit 15) (@Tropic.fork q6 (nat_lit 12)
     (Tropic.fork q6 11 (fun h => q18) fun h => q20) (@Tropic.fork q6 (nat_lit 13) (fun (h : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (dim (Stage X k))) (@Scale.R.val G 2))
     (@Tropic.fork q6 (nat_lit 14) (fun h => Scale.R.val (dim (Stage X k))) (fun (h : ℕ) => @Tropic.Op.sub q6 q21 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (dim (Stage X k)))
     (@Scale.R.val G 2)))))) (Tropic.fork q6 18 (Tropic.fork q6 16 (fun h => q21) (Tropic.fork q6 17 (fun h => q24) fun h => q22)) (Tropic.fork q6 19 (fun h => q23) (Tropic.fork q6 20 (fun h => Tropic.Step.cost q6 q22) fun h => q25)))))
   have q27 := Tropic.spot_intro q6 q26 4 (Scale.v G) 17 rfl rfl
   have q28 := Tropic.spot_intro q6 q26 5 (Tropic.Step.cost q6 (Scale.v G)) 17 rfl rfl
   have q29 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q3 (Scale.v G))
   have q30 := Tropic.Mag.weak _ _ _ q14 _ _ q27 _ _ q28 (Tropic.Step.cost_lb q6 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q13) q29
   have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q30
   have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 17 rfl rfl))) _ q31
   have q33 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) 17 rfl rfl
   have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ q27 q13 q12 _ q32 q33
   have q35 := Tropic.spot_intro q6 q26 2 (Tropic.Step.cost q6 q3) 17 rfl rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q3 q7) (@Iff.refl _) (@And.right _ _ (@Clock.S_trigger G c))
   have q37 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q36) q29
   have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q26 _ q3 _ (@Tropic.spot_intro q6 q26 2 _ 17 rfl rfl) (@Tropic.Mag.leftMark q6 _ q3 _ (@Tropic.Mag.rootMark q6 _))) _ q37
   have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 _ _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl))) _ q38
   have q42 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) q4 q12 _ q39
     (@Tropic.checked q6 q26 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q40) :)
   have q43 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q42)
   have q44 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q16) (@Iff.refl _) q43
   have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl)
   have q53 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q49)
   have q56 := fun (q54 : Tropic.Good q6 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q54)
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 8 _ 17 rfl rfl) q17 _ (Tropic.spot_intro q6 q26 9 q17 17 rfl rfl)
     (@Tropic.Op.subRow q6 q17 _))) _ (@Tropic.Lin.radd q6 q26 q19 _ (@Tropic.spot_intro q6 q26 10 q19 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 7 _ 17 rfl rfl) q18 _ (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl)
     (@Tropic.Op.subRow q6 q18 _))
   have q63 := Tropic.spot_intro q6 q26 8 (Tropic.Step.zero q6) 17 rfl rfl
   have q64 := Tropic.Lin.ofGood _ _ false q18 false _ _ q63 rfl
   have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q18 _ q62) (Tropic.Pack.spot (Nat.pow 17 8)) q64
   have q69 := Tropic.Lin.ofZero _ _ false q18 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q20 _ (@Tropic.spot_intro q6 q26 12 q20 17 rfl rfl) _ _ q63 q18 _ (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl)
     (@Tropic.Op.subRow q6 q18 _)))
   have q83 := Tropic.Mag.ofUnit _ _ q22 _ q49
   have q85 := Tropic.spot_intro q6 q26 14 (Scale.R.val (dim (Stage X k))) 17 rfl rfl
   have q87 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q6 q26 13 _ 17 rfl rfl) _ _ q85 _ _ (@Tropic.Op.scaleMul q6 _ _ _ 2 1 (@Tropic.Op.flipMul q6 _ _ _ (@Tropic.Op.divRow q6 _ _)) (@Tropic.Op.scaleInv q6 _ 0 1
     (Tropic.Op.castRow q6 2)))
   have q88 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q87) _ (@Tropic.Lin.rzTimes q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 15 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 13 _ 17 rfl rfl) q21 _
     (Tropic.spot_intro q6 q26 16 q21 17 rfl rfl) (@Tropic.Op.subRow q6 q21 _)) 2)
   have q89 := Tropic.spot_intro q6 q26 15 (@Tropic.Op.sub q6 q21 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (dim (Stage X k))) (@Scale.R.val G 2))) 17 rfl rfl
   have q90 := @Iff.mp (Scale.R.val (Scale.res G q3 * q2) ≤ Scale.R.val (dim (Stage X k) / 2)) (@Tropic.Good q6 true true (@Tropic.Op.sub q6 q21 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val
     (dim (Stage X k))) (@Scale.R.val G 2)))) (@Tropic.Op.leSub q6 q21 _) (@Iff.mp _ _ (@RTrop.le G _ _) l)
   have q91 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q89 q90) 2
   have q100 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q26 q19 _ (Tropic.spot_intro q6 q26 10 q19 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q26 7 _ 17 rfl rfl) q18 _ (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl)
     (@Tropic.Op.subRow q6 q18 _)) _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q20 _ (Tropic.spot_intro q6 q26 12 q20 17 rfl rfl) _ _ q63 q18 _ (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) (@Tropic.Op.subRow q6 q18 _)))
   have q101 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 7 _ 17 rfl rfl) _ _ q63 q17 _ (Tropic.spot_intro q6 q26 9 q17 17 rfl rfl) (@Tropic.Op.subRow q6 q17 _))) _ q100
   have q102 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q6))
   have q103 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q63 q102) 2
   have q104 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q101) _ q103
   have q126 := @Iff.mp _ (Tropic.Cmp q6 q23 (Scale.R.val (dim (Stage X k))) q7) (@RTrop.grow G (Clock.d c) (dim (Stage X k)) 1) vol
   have q136 := Tropic.spot_intro q6 q26 20 (Tropic.Step.cost q6 q22) 17 rfl rfl
   have q137 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q22 q7) (@Iff.refl _) (@And.right _ _ (@Clock.q_trigger G c))
   have q138 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) _ _ q136 (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q137) (Tropic.Mag.twoMark q6 q22)
   have q166 := Tropic.Mag.marked _ _ _ _ _ q136 (Tropic.Mag.rootMark q6 q22)
   have q180 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q25 _ (Tropic.spot_intro q6 q26 21 q25 17 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) q22 _
     (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) (@Tropic.Op.subRow q6 q22 q23)))
   have q187 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q49)
   have q188 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl)
   have q198 := fun (q196 : Tropic.Good q6 true true q22) => have q197 := (Tropic.Step.sign_zero q6 q22 (trop_hnatCast (Clock.q c)) q196 :); (Tropic.Step.cmp_z _ _ _ _ q137 q197 :)
   have q203 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) q137 q12
   have q205 := Tropic.checked q6 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 18))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18)))))) 17 rfl rfl
   have q214 := fun (q212 : Tropic.Good q6 true true q3) => have q213 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (Clock.S c)) q212 :); (Tropic.Step.cmp_z _ _ _ _ q36 q213 :)
   have q219 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ q35
   have q222 := Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 q22)
   have q225 := fun (q220 : Tropic.Cmp q6 q14 (Tropic.Step.cost q6 q3) q7) => have q221 := (Tropic.Mag.forceMark _ _ _ _ _ q35 _ (@Tropic.Mag.plus q6 q26 q22 _ q53 _ (@Tropic.Mag.weak q6 q26 q22 q14 _ _ q35 q7 _
     (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) q220 (@Tropic.Step.cmp_link q6 q14 q3 _ (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q36)) (Tropic.Mag.twoMark q6 q22))) (@Tropic.checked q6 q26 _ 17 rfl rfl) :);
     have q223 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q35 q221) _ q222 :); have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) q36 q12 _
     (Tropic.Mag.plus _ _ _ _ q83 _ q223) (@Tropic.checked q6 q26 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q224 :)
   have q226 := Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q36)
   have q227 := Tropic.Mag.weak _ _ _ q14 _ _ q35 _ _ (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) (Tropic.Step.cost_ub _ _ q225) q226 (Tropic.Mag.twoMark q6 (Scale.v G))
   have q231 := fun (q1 : ¬AlmostLE (Clock.d c) q2 0) => have q51 := (fun (q50 : ¬Grow (Clock.d c) 1 (max (q2 - 0) 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q50) :); have q52 := (@Iff.mp _ (Tropic.Cmp q6 q23 q7 q18) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q51) :); have q73 := (fun (q68 : ¬Tropic.Good q6 false false q19) => have q70 := (Tropic.Lin.ofGood _ _ false q18 false _ _ (Tropic.spot_intro q6 q26 12 q20 17 rfl rfl) (@Tropic.Op.maxComp q6 _ _ q68) :);
     have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q64 (Tropic.Pack.spot (Nat.pow 17 12)) q70 :); (Tropic.Lin.finish q6 q26 false q18 false (Tropic.Pack.spot (Nat.pow 17 11))
     (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q71) 0 (@Tropic.checked q6 q26 _ 17 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q52 q12) :) :);
     have q75 := (fun (q67 : Tropic.Cmp q6 q14 q18 q19) => Tropic.Step.cmp_link _ _ _ _ q67 (Tropic.Step.cmp_link _ _ _ _ q52 q12) (Classical.byContradiction q73) :); have q76 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q6 q26 10 q19 17 rfl rfl) q75 :); have q79 := (fun (q61 : ¬Tropic.Cmp q6 q14 q18 q17) => have q66 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q26 9 q17 17 rfl rfl) q61 :);
     have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) q76 :); (Tropic.Lin.finish q6 q26 false q18 true (Tropic.Pack.spot (Nat.pow 17 11))
     (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) (Tropic.Pack.spot
     (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q77) 0 (@Tropic.checked q6 q26 _ 17 rfl rfl)
     (Tropic.Step.cmp_link _ _ _ _ q52 q12) :) :); have q80 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) (Tropic.Step.cmp_link _ _ _ _ q52 q12) :); have q106 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q73) :); have q107 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q6 q26 10 q19 17 rfl rfl) q106 :); have q114 := (fun (q109 : Tropic.Good q6 true true q20) =>
     have q110 := (Tropic.Step.sign_zero _ q20 (@Tropic.Op.maxY q6 _ _) q109 :); have q111 := (Tropic.Lin.ofGood _ _ false q18 false _ _ (Tropic.spot_intro q6 q26 12 q20 17 rfl rfl) q110 :); have q112 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 17 8)) q64 (Tropic.Pack.spot (Nat.pow 17 12)) q111 :); (Tropic.Lin.finish q6 q26 false q18 false (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
     (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q112) 0 (@Tropic.checked q6 q26 _ 17 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q52 q12) :) :); have q116 := (fun (q99 : ¬Tropic.Promo q6 true q20 q17) =>
     have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 9 q17 17 rfl rfl) q99 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) q105 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 10))) q107 :); (Tropic.Lin.finish q6 q26 true q20 true (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.spot_intro q6 q26 12 q20 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 8)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 10))))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q108) 0 (@Tropic.checked q6 q26 _ 17 rfl rfl) q114 :) :); have q118 := (fun (q98 : ¬Tropic.Good q6 true false q17) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q116)
     (Tropic.Step.sign_cover _ _ q98) :); have q207 := (fun (q46 : Tropic.Promo q6 true q3 q15) => have q60 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q46) (Tropic.Step.cmp_z _ _ _ _ q36) :);
     have q81 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q26 6 q15 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 9 q17 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 16 q21 17 rfl rfl) rfl (Tropic.Step.prod_nz q6 q15 q17 q21 rfl q60 q80) :);
     have q82 := (Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q81) :); have q97 := (fun (q95 : ¬Tropic.Good q6 true false q15) => Tropic.Step.promo_sign _ _ _ _ q46 (Tropic.Step.sign_cover _ _ q95) :);
     have q119 := (Tropic.Step.prod_sign q6 q15 q17 q21 rfl false false (Classical.byContradiction q97) (Classical.byContradiction q118) :); have q121 := (fun (q94 : Tropic.Good q6 true true q21) =>
     Tropic.Step.prod_nz q6 q15 q17 q21 rfl q60 q80 (Tropic.Step.sign_zero _ _ q119 q94) :); have q123 := (fun (q86 : ¬Tropic.Promo q6 true q21 (Scale.R.val (dim (Stage X k)))) => have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q86) _ q91 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q88) _ q92 :); (Tropic.Lin.finish q6 q26 true q21 true (Tropic.Pack.spot
     (Nat.pow 17 16)) (Tropic.spot_intro q6 q26 16 q21 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 17 14)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16)))) 2))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))) 2))) q93 1 (@Tropic.checked q6 q26 _ 17 rfl rfl) q121 :) :);
     have q124 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123) :); have q125 := (Tropic.Step.cmp_link _ q14 _ _ q124 (Tropic.Step.prod_nz q6 q15 q17 q21 rfl q60 q80) :); have q128 := (Tropic.Mag.weak _ _ _ q14 _ _
     (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 6 q15 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q46) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 q22) :); have q132 := (fun
     (q48 : Tropic.Cmp q6 q14 q24 q7) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) q48 q56 (Tropic.Mag.twoMark q6 q22) :);
     have q58 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q53 _ q57) (@Tropic.checked q6 q26 _ 17 rfl rfl) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) q52 q12 q58 :); have q84 := (Tropic.Mag.plus _ _ _ _ q59 _ q82 :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _ q85 _ _
     (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) q126 q125 q58 :); have q129 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q127 _ q128) _ (@Tropic.Mag.plus q6 q26 q22 _ (@Tropic.Mag.weak q6 q26 q22 q14 q18 _
     (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) q17 _ (Tropic.spot_intro q6 q26 9 q17 17 rfl rfl) (Classical.byContradiction q79) (Tropic.Step.cmp_link _ _ _ _ q52 q12) (Tropic.Mag.twoMark q6 q22)) _ (@Tropic.Mag.weak q6 q26 q22 q14 q21 _
     (Tropic.spot_intro q6 q26 16 q21 17 rfl rfl) _ _ q85 q124 (Tropic.Step.prod_nz q6 q15 q17 q21 rfl q60 q80) (Tropic.Mag.twoMark q6 q22))) :); have q130 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) _ q129 :);
     have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) q36 q12 _ q130 (@Tropic.checked q6 q26 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q131 :) :);
     have q133 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.cost_ub _ _ q132) q56 :); have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) (@Scale.R.mod G
     (Scale.res G q22)) q133 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q146 := (fun (q135 : Tropic.Cmp q6 q14 q23 q22) => have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) q135 q133 (Tropic.Mag.twoMark q6 q22) :); have q140 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q26 q22 _ (@Tropic.Mag.weak q6 q26 q22 q14 q24 _
     (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) (Tropic.Step.cost_ub _ _ q132) q56 (Tropic.Mag.twoMark q6 q22)) _ (@Tropic.Mag.marked q6 q26 q22 q22 _
     (@Tropic.spot_intro q6 q26 20 _ 17 rfl rfl) (@Tropic.Mag.rootMark q6 q22))) _ (Tropic.Mag.plus _ _ _ _ q138 _ q139) :); have q141 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) _ q140
     (@Tropic.checked q6 q26 _ 17 rfl rfl) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) q52 q12 q141 :);
     have q143 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q142 _ q82) :); have q144 := (Tropic.Mag.plus _ _ _ _ q143 _ (@Tropic.Mag.plus q6 q26 q22 _ (@Tropic.Mag.plus q6 q26 q22 _
     (@Tropic.Mag.weak q6 q26 q22 q23 _ _ q85 q7 _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) q126 q125 q141) _ q128) _ (@Tropic.Mag.plus q6 q26 q22 _ (@Tropic.Mag.weak q6 q26 q22 q14 q18 _ (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) q17 _
     (Tropic.spot_intro q6 q26 9 q17 17 rfl rfl) (Classical.byContradiction q79) (Tropic.Step.cmp_link _ _ _ _ q52 q12) (Tropic.Mag.twoMark q6 q22)) _ (@Tropic.Mag.weak q6 q26 q22 q14 q21 _
     (Tropic.spot_intro q6 q26 16 q21 17 rfl rfl) _ _ q85 q124 (Tropic.Step.prod_nz q6 q15 q17 q21 rfl q60 q80) (Tropic.Mag.twoMark q6 q22)))) :); have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) q36 q12 _ q144 (@Tropic.checked q6 q26 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q145 :) :); have q147 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
     (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) q146 (Tropic.Step.cmp_z _ _ _ _ q137) :); have q149 := (fun (q47 : ¬Tropic.Cmp q6 (Scale.v G) q22 q7) =>
     have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) q47 q12 _ (Tropic.Mag.plus _ _ _ _ q134 _ q147) (@Tropic.checked q6 q26 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q148 :) :); have q150 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q22) (Classical.byContradiction q149) :); have q151 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q25) (@Iff.refl _) q150 :); have q191 := (fun
     (q153 : Tropic.Promo q6 true q22 q23) => have q155 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q153) (Tropic.Step.cmp_z _ _ _ _ q137) :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) (@Scale.R.mod G (Scale.res G q22)) q155 (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q164 := (fun (q158 : Tropic.Cmp q6 q14 q24 q7) =>
     have q159 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) _ (@Tropic.Mag.plus q6 q26 q14 _ (@Tropic.Mag.ofUnit q6 q26 q14 _ (Tropic.Mag.negUnit _ _ _ q49)) _ (@Tropic.Mag.weak q6 q26 q14 q14 q24 _
     (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) q7 _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) q158 q56 (@Tropic.Mag.rootMark q6 q14))) (@Tropic.checked q6 q26 _ 17 rfl rfl) :); have q160 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) q159 :); have q161 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q49) _ q160 :); have q162 := (Tropic.Mag.plus _ _ _ _ q161 _ (@Tropic.Mag.plus q6 q26 q14 _
     (@Tropic.Mag.weak q6 q26 q14 q14 q23 _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) q24 _ (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) (@Tropic.Step.cost_lb q6 q23) q155 (@Tropic.Mag.rootMark q6 q14)) _
     (@Tropic.Mag.weak q6 q26 q14 q14 q22 _ (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q153) (Tropic.Step.cmp_z _ _ _ _ q137)
     (@Tropic.Mag.rootMark q6 q14))) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) q137 q12 _ q162 (@Tropic.checked q6 q26 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q163 :) :); have q165 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) (Tropic.Step.cost_ub _ _ q164) q56
     (Tropic.Mag.twoMark q6 q22) :); have q173 := (fun (q157 : Tropic.Cmp q6 q14 q23 q22) => have q167 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q165 _ q166) _ (@Tropic.Mag.plus q6 q26 q22 _ q138 _
     (@Tropic.Mag.weak q6 q26 q22 q14 q23 _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) q22 _ (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) q157 q155 (Tropic.Mag.twoMark q6 q22))) :); have q168 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) _ q167 (@Tropic.checked q6 q26 _ 17 rfl rfl) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) q52 q12 q168 :); have q170 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q169 _ q82) :); have q171 := (Tropic.Mag.plus _ _ _ _ q170 _ (@Tropic.Mag.plus q6 q26 q22 _
     (@Tropic.Mag.plus q6 q26 q22 _ (@Tropic.Mag.weak q6 q26 q22 q23 _ _ q85 q7 _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) q126 q125 q168) _ q128) _ (@Tropic.Mag.plus q6 q26 q22 _ (@Tropic.Mag.weak q6 q26 q22 q14 q18 _
     (Tropic.spot_intro q6 q26 11 q18 17 rfl rfl) q17 _ (Tropic.spot_intro q6 q26 9 q17 17 rfl rfl) (Classical.byContradiction q79) (Tropic.Step.cmp_link _ _ _ _ q52 q12) (Tropic.Mag.twoMark q6 q22)) _ (@Tropic.Mag.weak q6 q26 q22 q14 q21 _
     (Tropic.spot_intro q6 q26 16 q21 17 rfl rfl) _ _ q85 q124 (Tropic.Step.prod_nz q6 q15 q17 q21 rfl q60 q80) (Tropic.Mag.twoMark q6 q22)))) :); have q172 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _
     (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) q36 q12 _ q171 (@Tropic.checked q6 q26 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q172 :) :); have q174 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
     (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) q173 (Tropic.Step.cmp_z _ _ _ _ q137) :); have q176 := (fun (q154 : ¬Tropic.Cmp q6 (Scale.v G) q22 q7) =>
     have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) q154 q12 _ (Tropic.Mag.plus _ _ _ _ q156 _ q174) (@Tropic.checked q6 q26 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q175 :) :); have q177 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q22) (Classical.byContradiction q176) :); have q178 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q25) (@Iff.refl _) q177 :);
     have q181 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) q173 :); have q185 := (fun (q179 : ¬Tropic.Promo q6 false q23 q25) => have q182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q26 21 q25 17 rfl rfl) q179 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))) q181 (Tropic.Pack.spot (Nat.pow 17 21)) q182 :); (Tropic.Lin.finish q6 q26 true q23 true
     (Tropic.Pack.spot (Nat.pow 17 19)) (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 21)) (Tropic.Pack.spot (Nat.pow 17 19)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))) (Tropic.Pack.spot (Nat.pow 17 21)))) (Tropic.Lin.plus _ _ _ _ _ q180 _ q183) 0
     (@Tropic.checked q6 q26 _ 17 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q153) :) :); have q186 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q185) :); have q189 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q187 _ q188) _ (@Tropic.Mag.plus q6 q26 _ _ (@Tropic.Mag.weak q6 q26 _ q14 q24 _ (Tropic.spot_intro q6 q26 17 q24 17 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl)
     (Tropic.Step.cost_ub _ _ q164) q56 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q26 _ q14 q23 _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) q25 _ (Tropic.spot_intro q6 q26 21 q25 17 rfl rfl) q186 q155
     (@Tropic.Mag.twoMark q6 _))) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 21 q25 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) q178 (Tropic.Step.cmp_link _ q14 _ _ q186 q155) _ q189
     (@Tropic.checked q6 q26 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q190 :) :); have q192 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) q191 :); have q200 := (fun
     (q152 : ¬Tropic.Promo q6 true q22 q25) => have q193 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 21 q25 17 rfl rfl) q152 :); have q194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 19))) q192 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21))) q193 :); have q195 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q22 _ (@Tropic.Lin.radd q6 q26 q25 _
     (Tropic.spot_intro q6 q26 21 q25 17 rfl rfl) q23 _ (Tropic.spot_intro q6 q26 19 q23 17 rfl rfl) q22 _ (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) (@Tropic.Op.subRow q6 q22 q23))) _ q194 :); (Tropic.Lin.finish q6 q26 true q22 true
     (Tropic.Pack.spot (Nat.pow 17 18)) (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 21)) (Tropic.Pack.spot (Nat.pow 17 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21))))) q195 0 (@Tropic.checked q6 q26 _ 17 rfl rfl) q198 :) :);
     have q201 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q200) :); have q202 := (Tropic.Step.cmp_link _ q14 _ _ q201 (Tropic.Step.cmp_z _ _ _ _ q137) :); have q204 := (Tropic.Mag.weak _ _ _ q14 _ _
     (Tropic.spot_intro q6 q26 18 q22 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 21 q25 17 rfl rfl) q201 (Tropic.Step.cmp_z _ _ _ _ q137) (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q26 21 q25 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 1 q7 17 rfl rfl) q151 q202 _ (Tropic.Mag.plus _ _ _ _ q203 _ q204) q205 :); (Tropic.Mag.finish _ _ q206 :) :); have q208 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q26 6 q15 17 rfl rfl) q207 :); have q216 := (fun (q45 : ¬Tropic.Promo q6 true q3 q16) => have q209 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q16 17 rfl rfl) q45 :);
     have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q208 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q209 :); have q211 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q3 _
     (@Tropic.Lin.radd q6 q26 q16 _ (@Tropic.spot_intro q6 q26 0 q16 17 rfl rfl) q15 _ (@Tropic.spot_intro q6 q26 6 q15 17 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) (@Tropic.Op.subRow q6 q3 q15))) _ q210 :);
     (Tropic.Lin.finish q6 q26 true q3 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
     (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) q211 0
     (@Tropic.checked q6 q26 _ 17 rfl rfl) q214 :) :); have q217 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q216) :); have q218 := (Tropic.Step.cmp_link _ q14 _ _ q217 (Tropic.Step.cmp_z _ _ _ _ q36) :);
     have q228 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q6 q26 3 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q26 0 q16 17 rfl rfl) q217 (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
     have q229 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q187 _ q219) _ (Tropic.Mag.plus _ _ _ _ q227 _ q228) :); have q230 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) q44 q218 _ q229 (@Tropic.checked q6 q26 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q230 :)
   exact Classical.byContradiction q231)

/-- Modulo negligible, capture prefix moment difference by interval moment after return. -/
theorem finds (f : F.Within 0 1) (vol : (Stage X k).dim ≼ₐ[c.d] 1)
    (len : k < c.M) (i j : Stop k) :
    F.moment (left X i) - F.moment (left X j) ≤ₐ[c.d]
      (strum c F).moment (band X j i) := by
  have l : F.moment (left X i) - F.moment (left X j) ≤
      (strum c F).moment (band X j i) + cost c F (early j) := by
    have s := (strum c F).supermodular_moment (left X i) (right X j)
    have m : (strum c F).moment (left X i ⊔ right X j) ≤ (strum c F).moment ⊤ :=
      moment_mono ((axis c X).within f) le_top
    rw [moment_top] at m
    unfold cost band
    unfold left right at s m ⊢
    linarith only [s,m,improves c F (early i)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := moment F (left X i) - moment F (left X j)
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := q2 - moment (strum c F) (band X j i)
   let q7 := max q6 0
   let q8 := Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)
   let q9 : (Tropic.Basis q5) := { base := 27, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => max (cost c F (early j) - 0) 0) (Tropic.fork q5 1 (fun h => Tropic.Step.one q5) fun h => q7)) (Tropic.fork q5 4
                                     (Tropic.fork q5 3 (fun h => q8) fun h => q6) (Tropic.fork q5 5 (fun h => moment (strum c F) (band X j i)) fun h => q2))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 q7 q6)
     (Tropic.fork q5 8 (fun h => Tropic.Step.zero q5) fun h => cost c F (early j))) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => moment (strum c F) (band X j i) + cost c F (early j)) fun h => Tropic.Op.sub q5 q2 (moment (strum c F)
     (band X j i) + cost c F (early j))) (Tropic.fork q5 12 (fun h => cost c F (early j) - 0) fun h => Tropic.Op.sub q5 (max (cost c F (early j) - 0) 0) (cost c F (early j) - 0)))) }
   have q10 := Tropic.spot_intro q5 q9 7 (Tropic.Op.sub q5 q7 q6) 27 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q5 q9 4 q6 27 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q7 27 rfl rfl) (Tropic.Op.subRow q5 q7 q6)
   have q12 := Tropic.spot_intro q5 q9 8 (Tropic.Step.zero q5) 27 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 3 q8 27 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q5 q9 2 q7 27 rfl rfl) (Tropic.Op.subRow q5 q7 (Tropic.Step.zero q5))
   have q14 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 4 q6 27 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 27 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 6 q2 27 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _))) _ q14
   have q16 := Tropic.spot_intro q5 q9 12 (cost c F (early j) - 0) 27 rfl rfl
   have q17 := Tropic.spot_intro q5 q9 9 (cost c F (early j)) 27 rfl rfl
   have q18 := Tropic.Op.subRow q5 (cost c F (early j)) (Tropic.Step.zero q5)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q12 _ _ q17 q18) _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 13 _ 27 rfl rfl) _ _ q16 _ _
     (@Tropic.spot_intro q5 q9 0 _ 27 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 27 rfl rfl) rfl) _
     (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 10 _ 27 rfl rfl) q2 _ (@Tropic.spot_intro q5 q9 6 q2 27 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q19
   have q21 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q20)
   let q24 := Tropic.Step.two q5
   have q29 := Tropic.Lin.ofGood _ _ false q7 false _ _ q12 rfl
   have q32 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))) 27 rfl rfl
   have q41 := Tropic.Op.maxX q5 (cost c F (early j) - 0) (Tropic.Step.zero q5)
   have q42 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q9 13 _ 27 rfl rfl) q41
   have q44 := Tropic.spot_intro q5 q9 11 (Tropic.Op.sub q5 q2 (moment (strum c F) (band X j i) + cost c F (early j))) 27 rfl rfl
   have q45 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (moment (strum c F) (band X j i) + cost c F (early j)))) (@Tropic.Op.leSub q5 q2 _) l
   have q55 := Tropic.spot_intro q5 q9 1 (Tropic.Step.one q5) 27 rfl rfl
   have q56 := Tropic.Mag.rootMark q5 (Scale.res G (hnatCast (Clock.q c)))
   have q59 := Tropic.spot_intro q5 q9 0 (max (cost c F (early j) - 0) 0) 27 rfl rfl
   have q60 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q5) (max (cost c F (early j) - 0) 0)) (@Iff.refl _) (@cost_low _ _ _ _ _ _ qi1 _ f vol len j)
   have q61 := Tropic.checked q5 q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
   have q63 := fun (q1 : ¬AlmostLE (Clock.d c) q2 (moment (strum c F) (band X j i))) => have q26 := (fun (q25 : ¬Tropic.Cmp q5 (Scale.res G (hnatCast (Clock.q c))) (Tropic.Step.one q5) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :);
     have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@cost_low G kx C c X k qi1 F f vol len j))) :); have q34 := (fun (q23 : ¬Tropic.Cmp q5 q24 q7 q8) =>
     have q28 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q9 3 q8 27 rfl rfl) q23 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 8)) q29 (Tropic.Pack.spot (Nat.pow 27 3)) q28 :);
     have q31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q9 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q13)) _ q30 :); (Tropic.Lin.finish q5 q9 false q7 false (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q5 q9 2 q7 27 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 3)))) q31 0 q32 q27 :) :); have q37 := (fun (q22 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q7 q6)) => have q35 := (Tropic.Op.maxComp q5 q6 (Tropic.Step.zero q5) q22 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 q35 :) :); have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q38) :); have q50 := (fun (q47 : Tropic.Good q5 true true q8) => have q48 := (Tropic.Step.sign_zero _ q8 (Tropic.Op.maxY q5 q6 (Tropic.Step.zero q5)) q47 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 q48 :) :); have q52 := (fun (q3 : ¬Tropic.Promo q5 true q8 (max (cost c F (early j) - 0) 0)) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q5 q9 0 _ 27 rfl rfl) q3 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q40 (Tropic.Pack.spot (Nat.pow 27 13)) q42 :); have q46 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q44 q45) _ q43 :); (Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 27 3)) (@Tropic.spot_intro q5 _ 3 q8 27 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q46) 0
     (@Tropic.checked q5 q9 _ 27 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q54 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q27 :);
     have q57 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q5 q9 2 q7 27 rfl rfl) (Classical.byContradiction q26) (@Tropic.Step.cmp_z q5 _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@cost_low G kx C c X k qi1 F f vol len j))) q56 :);
     have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q5 q9 _ _ (@Tropic.Mag.weak q5 q9 _ q24 q7 _ (Tropic.spot_intro q5 q9 2 q7 27 rfl rfl) q8 _ (Tropic.spot_intro q5 q9 3 q8 27 rfl rfl) (Classical.byContradiction q34) q27
     (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q9 _ q24 q8 _ (Tropic.spot_intro q5 q9 3 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 0 _ 27 rfl rfl) q53 q54 (@Tropic.Mag.twoMark q5 _))) :);
     have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q59 _ _ q55 q60 (Tropic.Step.cmp_link _ q24 _ _ q53 q54) _ q58 q61 :); (Tropic.Mag.finish _ _ q62 :)
   exact Classical.byContradiction q63)

end Keys
end OAI.NumberTheory.EllipticRank.SAM
