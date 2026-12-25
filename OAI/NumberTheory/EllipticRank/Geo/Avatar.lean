-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Lens
public import OAI.NumberTheory.EllipticRank.FW.Cube

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

open FW

def prize (p : (fixed Stage)) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.coin (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.coin ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q5 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                           exact Transfer.doneClose _ _ q8))
def mist (p : (fixed Stage)) : ℝˢ := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℝ) (fun ρ => Stage.streak (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℝ) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Stage.streak ρ.2) _ (fixed ℝ) _ q4 (@Transfer.tr_std q1 Type ℝ) :);
                                            (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                          exact Transfer.doneClose _ _ q8))

def move {s : Scene p} {i : Color} (h : s.Pending i) : Steps p :=
  Transfer.Prog.read { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue // (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2) } (fun
    (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue // (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2) }) => Step (delta% (delta% (delta% (delta% ρ.1).1).1).2))
    (fun (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue // (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2) }) => {
     s := (delta% (delta% (delta% ρ.1).1).2), i := (delta% (delta% ρ.1).2), active := ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ =>
         ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) hpb0))) : ∀ (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue // (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2) }), (delta% (delta% (delta% ρ.1).1).2).n (delta% (delta% ρ.1).2) < Stage.full (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) ρ }) (Transfer.Prog.assumeProof ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) × Hue) => (delta% (delta% ρ.1).2).n (delta% ρ.2) < Stage.full (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Scene.Pending s i) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun (ρ : (_ : PUnit.{1}) × Stage) => Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun (ρ : (_ : PUnit.{1}) × Stage) => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) (fixed Stage) Transfer.Prog.empty p) s) i) h) (Steps p) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q24 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
         Board ρ.2) q7 _ s _ q5 q10 q6 :); have q22 := (fun (q8 : ShelfModel.Sample → Hue) (q9 : Rep q4.stage i q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q8 q11 q9 :);
         have q13 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q12 :); have q21 := (fun (q14 : Reidx q4.stage) (q15 : ∀ (i : ShelfModel.Sample), (q5 (q14.run i)).n (q8 (q14.run i)) < Stage.full (q2
         (q4.run (q14.run i))) (q8 (q14.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
         (Rep.reidx q3 q4) q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q7 _ s _ (fun i => q5 (q14.run i)) q16 (Rep.reidx q6 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q8
         (q14.run i)) q17 (Rep.reidx q9 q14) :); have q19 := (@Transfer.Prog.models_assumeProof q14.stage ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i)
         (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
         (fixed Stage) Transfer.Prog.empty p) s) i) h (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q14.run i))⟩, q5 (q14.run i)⟩, q8 (q14.run i)⟩) q15 q18 :); have q20 := (Transfer.Prog.fits _ (fun ρ => Step ρ.1.1.1.2) (fun ρ =>
         { s := ρ.1.1.2, i := ρ.1.2, active := ρ.2 }) _ (Steps p) _ q19 (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); (Transfer.doneBase q14.stage _ q20 :) :); (Transfer.dischargeProof _ _ _ h _ q13 q21 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Hue) q22 :) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q25 :); (Transfer.discharge _ _ _ _ _ q26 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q27 :)
       exact Transfer.doneClose _ _ q29))

def stageMask (s : Scene p) : Masks p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => Mask (delta% (delta% ρ.1).2)) (fun ρ => scene (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) s) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2
                                                (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Mask ρ.2) _ _ q7 :);
                                                have q10 := (Transfer.Prog.fits _ (fun ρ => Mask ρ.1.2) (fun ρ => scene ρ.2) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Mask ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                                (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                              exact Transfer.doneClose _ _ q16))
def stageScope (s : Scene p) : Window p := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Stage) × Board (delta% ρ.2)) (fun ρ => Slot (delta% (delta% ρ.1).2) → Prop) (fun ρ => Seat (scene (delta% ρ.2))) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) s) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Board (q2
                                                  (q4.run i))) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                  (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q7 :);
                                                  have q10 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (scene ρ.2)) _ (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2)
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); have q12 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q12 :); (Transfer.discharge _ _ _ _ _ q13 q11 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q14 :)
                                                exact Transfer.doneClose _ _ q16))

/-- State subobject. -/
def store (s : Scene p) := a.view (stageScope s)

theorem legal_store : Legal a.store := by unfold store; exact fun I => plot_fun fun J r x a_1 => Plot.app (legal_view a J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat
  (scene ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))

variable (r : Stories p)

/-- State edge operator, identity if not pending. -/
def march (s : Scene p) (i : Color) :=
  if h : s.Pending i then a.run r (move h) else Hom.id V

theorem legal_march : Legal (a.march r) := by unfold march; exact fun (I : Probe) => plot_fun fun (J : Probe) (r_1 : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → FW.Scene p) (a_1 : Plot x) => plot_fun fun (J_1 : Probe) (r_2 : NSA.Obj.El
                                                (↑J_1 ⟶ᵢ ↑J)) (x_1 : NSA.Obj.El ↑J_1 → NSA.Obj.El Color) (a_2 : Plot x_1) => plot_dite (Transfer.Prog.plot_readProp ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun
                                                (ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun
                                                (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) => Hue) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun (ρ : (_ : PUnit.{1}) × Stage) => Board ρ.2) (legal_auto
                                                (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) (fixed Stage) Transfer.Prog.empty p) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r_2 J_1)
                                                (plot_id J_1)))) ‹Plot x_1›)) (plot_fun fun (J_2 : Probe) (r_3 : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : ∀ (j : NSA.Obj.El ↑J_2), Scene.Pending (x (ieval r_2 (ieval r_3 j))) (x_1 (ieval r_3 j)))
                                                (a_3 : Plot x_2) => Plot.app (Plot.app (legal_run a J_2) (legal_auto r J_2))
                                                (Transfer.Prog.plot_read { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 } (fun
                                                (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) => Step ρ.1.1.1.2) (fun
                                                (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) =>
                                                { s := ρ.1.1.2, i := ρ.1.2, active := (fun (ρ : { ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue // ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2 }) => ρ.2) ρ })
                                                (Transfer.Prog.plot_assumeProof ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) =>
                                                ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) => Hue) (Transfer.Prog.plot_push
                                                ((_ : PUnit.{1}) × Stage) (fun (ρ : (_ : PUnit.{1}) × Stage) => Board ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) (fixed Stage) Transfer.Prog.empty p) J_2)
                                                (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app
                                                (legal_ieval_const r_3 J_2) (plot_id J_2))))))) (plot_fun fun (J_2 : Probe) (r : NSA.Obj.El (↑J_2 ⟶ᵢ ↑J_1)) (x_2 : ∀ (j : NSA.Obj.El ↑J_2), ¬Scene.Pending (x (ieval r_2 (ieval r j))) (x_1
  (ieval r j))) (a : Plot x_2) => legal_auto (Hom.id V) J_2)

/-- FW skeleton for any recipe. -/
def avatar : Skeleton p V where
  store := a.store
  edge := a.march r
  unit := G.res (prize p)
  signal := G.res (mist p)

variable (s : Scene p) (i : Color)

theorem march_fixed (h : ¬ s.Pending i) : a.march r s i = Hom.id V :=
  dif_neg h

theorem march_eq (h : s.Pending i) : a.march r s i = a.run r (move h) :=
  dif_pos h

theorem march_sends (h : s.Pending i) :
    (a.march r s i).image (a.store s) ≤ a.store (s.push i 1) := by
  rw [march_eq _ _ _ _ h]
  apply a.play_sends
  (suffices q0 : ∀ {x11 : Stage}, ∀ (x12 : Recipe x11), ∀ (x13 : Board x11), ∀ (x14 : Hue), ∀ (x15 : x13.n x14 < Stage.full x11 x14), @And (Gate (Stage.stock x11)
     (Recipe.table x12 { s := x13, i := x14, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, x11⟩, x13⟩, x14⟩, x15⟩ }))
     (∀ (j : (Stage.stock x11).slot), ∀ (x17 : (Stage.stock x11).slot), ∀ (y : (Stage.stock x11).Y), (Recipe.table x12 { s := x13, i := x14, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, x11⟩, x13⟩, x14⟩, x15⟩ } j x17 y ≠ 0) → (Seat
     (scene x13) x17) → @Seat x11 (@scene x11 (@Board.push x11 x13 x14 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) j) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q13 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q7
      let q42 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q13 q7 s) i
      have q51 := fun (q23 : ShelfModel.Stage) => have q49 := (fun (q24 : ShelfModel.Sample → Stage) (q25 : Rep q23 p q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q24
        (@Transfer.Prog.models_empty q23) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q26 :); have q48 := (fun (q28 : Reidx q23) (q29 : (i : ShelfModel.Sample) → Board (q24 (q28.run i)))
        (q30 : Rep q28.stage s q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q24 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q25 q28) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q13 _ s _ q29 q33 q30 :); have q46 := (fun (q31 : ShelfModel.Sample → Hue) (q32 : Rep q28.stage i q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ =>
        Hue) Color _ i _ q31 q34 q32 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q35 :); have q45 := (fun (q37 : Reidx q28.stage) (q38 : ∀ (i : ShelfModel.Sample), (q29 (q37.run i)).n
        (q31 (q37.run i)) < Stage.full (q24 (q28.run (q37.run i))) (q31 (q37.run i))) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q24 (q28.run (q37.run i)))
        (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q25 q28) q37) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q13 _ s _ (fun i => q29 (q37.run i)) q39 (Rep.reidx q30 q37) :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q31 (q37.run i)) q40 (Rep.reidx q32 q37) :); have q43 := (@Transfer.Prog.models_assumeProof q37.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i) q42 h (fun i => ⟨⟨⟨PUnit.unit, q24 (q28.run (q37.run i))⟩, q29 (q37.run i)⟩, q31 (q37.run i)⟩) q38 q41 :);
        have q44 := (Transfer.Prog.fits _ (fun ρ => Step ρ.1.1.1.2) (fun ρ => { s := ρ.1.1.2, i := ρ.1.2, active := ρ.2 }) _ (Steps p) _ q43 (@Transfer.Prog.rep_readType _ _ _ q7 _ q39) :); (Transfer.doneBase q37.stage _ q44 :) :);
        (Transfer.dischargeProof _ _ _ h _ q36 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type Hue) q46 :) :); (Transfer.discharge _ _ _ _ _ q27 q48 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 Type Stage) q49 :)
      let q57 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
      have q58 := @run._proof_1 p r (move h)
      let q71 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
      have q76 := fun (q60 : ShelfModel.Stage) => have q74 := (fun (q61 : ShelfModel.Sample → Stage) (q62 : Rep q60 p q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q61
        (@Transfer.Prog.models_empty q60) q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q63 :); have q73 := (fun (q65 : Reidx q60) (q66 : (i : ShelfModel.Sample) → Board (q61 (q65.run i)))
        (q67 : Rep q65.stage s q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q61 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q62 q65) :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q13 _ s _ q66 q68 q67 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q68 :); have q72 := (Transfer.Prog.fits _ (fun ρ => Slot ρ.1.2 → Prop)
        (fun ρ => Seat (scene ρ.2)) _ q71 _ q69 q70 :); (Transfer.doneBase q65.stage _ q72 :) :); (Transfer.discharge _ _ _ _ _ q64 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 Type Stage) q74 :)
      have q94 := fun (q79 : ShelfModel.Stage) => have q92 := (fun (q80 : ShelfModel.Sample → Stage) (q81 : Rep q79 p q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q80
        (@Transfer.Prog.models_empty q79) q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q82 :); have q91 := (fun (q84 : Reidx q79) (q85 : (i : ShelfModel.Sample) → Board (q80 (q84.run i))) (q86 : Rep q84.stage
        (Scene.push s i 1) q85) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q80 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q81 q84) :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q13 _ (Scene.push s i 1) _ q85 q87 q86 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q87 :); have q90 := (Transfer.Prog.fits _ (fun ρ =>
        Slot ρ.1.2 → Prop) (fun ρ => Seat (scene ρ.2)) _ q71 _ q88 q89 :); (Transfer.doneBase q84.stage _ q90 :) :); (Transfer.discharge _ _ _ _ _ q83 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 Type Stage) q92 :)
      have q115 := fun (q1 : ShelfModel.Stage) => have q113 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q110 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Recipe (q2 (q4.run i))) (q6 : Rep q4.stage r q5) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Board ρ.2) _ _ q8 :); have q109 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Board (q2 (q4.run (q10.run i)))) (q12 : Rep q10.stage s q11) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage)
        (fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q13 _ s _ q11 q16 q12 :);
        have q107 := (fun (q14 : ShelfModel.Sample → Hue) (q15 : Rep q10.stage i q14) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q14 q17 q15 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q18 :); have q106 := (fun (q20 : Reidx q10.stage) (q21 : ∀ (i : ShelfModel.Sample), (q11 (q20.run i)).n (q14 (q20.run i)) < Stage.full (q2 (q4.run (q10.run (q20.run i)))) (q14
        (q20.run i))) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q10.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q20) :); have q52 := (@Transfer.Prog.models_assumeProof q20.stage ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i) q42 h (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q20.run i)))⟩, q11 (q20.run i)⟩, q14 (q20.run i)⟩) q21 (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ _ _ q13 q7 s _ _ q22 (@Rep.reidx _ q13 _ s q11 q12 q20))
        (@Rep.reidx _ _ _ i q14 q15 q20)) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) (Transfer.Prog.readType
        ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q7) _ r _ (fun i => q5 (q10.run (q20.run i))) q22 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q5 q6 q10) q20) :); have q55 := (@Transfer.Prog.models_push q20.stage
        ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q7) q7 r)
        (move h) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q20.run i)))⟩, q5 (q10.run (q20.run i))⟩) (fun (x38 : ShelfModel.Sample) => @Step.mk (q2 (q4.run (q10.run (q20.run x38)))) (q11 (q20.run x38)) (q14 (q20.run x38)) ((@Subtype.mk
        (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q2
        (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q10) q20 x38))))) (q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q10) q20 x38))) (q14 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q4) q10) q20 x38))) (q21 x38)).2)) q54 q53 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@run._proof_1 p r (move h)) _ q55 :); have q59 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage)
        (fun ρ => Gates ρ.2) q57 q7 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q7) q7 r)
        (move h)) q57 q58) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q20.run i)))⟩) (fun (x43 : ShelfModel.Sample) => @Recipe.table (q2 (q4.run (q10.run (q20.run x43)))) (q5 (q10.run (q20.run x43))) (@Step.mk (q2 (q4.run (q10.run
        (q20.run x43)))) (q11 (q20.run x43)) (q14 (q20.run x43)) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2
        (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q10) q20 x43))))) (q11
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q10) q20 x43))) (q14 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q10) q20 x43))) (q21 x43)).2))) q22 q56 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q76) _ (@Transfer.Prog.models_push _ _ _ q13 q7 s _ _ q22 (@Rep.reidx _ q13 _ s q11 q12 q20)) :); have q78 := (@Transfer.Prog.models_push q20.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
        Scope ρ.1.2) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q57 q7 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ =>
        Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.readType
        ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q7) q7 r) (move h)) q57 q58)) (stageScope s) (fun (x47 : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (⟨PUnit.unit, q2 (q4.run (q10.run
        (q20.run x47)))⟩) (@Recipe.table (q2 (q4.run (q10.run (q20.run x47)))) (q5 (q10.run (q20.run x47))) (@Step.mk (q2 (q4.run (q10.run (q20.run x47)))) (q11 (q20.run x47)) (q14 (q20.run x47)) ((@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) =>
        Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q2
        (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q10) q20 x47))))) (q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q10) q20 x47))) (q14 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q4) q10) q20 x47))) (q21 x47)).2)))) (fun i => Seat (scene (q11 (q20.run i)))) q59 q77 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q13 _ s _ (fun i => q11 (q20.run i)) q22
        (Rep.reidx q12 q20) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q14 (q20.run i)) q95 (Rep.reidx q15 q20) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i =>
        1) q96 (@Transfer.tr_std q20.stage ℕ 1) :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s i 1) _ q97 :); have q99 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
        Board ρ.2) q13 q7 (Scene.push s i 1) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q20.run i)))⟩) (fun i => Board.push (q11 (q20.run i)) (q14 (q20.run i)) 1) q22 q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q94) _ q99 :); have q101 := (@Transfer.Prog.models_push q20.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Scope ρ.1.2) (fun ρ => Scope ρ.1.1.2) q71 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q57 q7 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
        (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
        Recipe ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q7) q7 r) (move h)) q57 q58)) (stageScope s)) (stageScope (Scene.push s i 1)) (fun (x55 : ShelfModel.Sample) => @Sigma.mk
        ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Scope ρ.1.2) (@Sigma.mk ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) (⟨PUnit.unit, q2 (q4.run (q10.run (q20.run x55)))⟩) (@Recipe.table (q2 (q4.run (q10.run (q20.run x55))))
        (q5 (q10.run (q20.run x55))) (@Step.mk (q2 (q4.run (q10.run (q20.run x55)))) (q11 (q20.run x55)) (q14 (q20.run x55)) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) =>
        Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q2 (@Reidx.run q1 q4 (@Reidx.run (@Reidx.stage q1 q4) q10 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q4) q10) q20 x55))))) (q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q10) q20 x55))) (q14 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q4) q10) q20 x55))) (q21 x55)).2)))) (Seat (scene (q11 (q20.run x55)))))
        (fun i => Seat (scene (Board.push (q11 (q20.run i)) (q14 (q20.run i)) 1))) q78 q100 :); have q102 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i : (Stage.stock ρ.1.1.1.2).slot)
        (y : (Stage.stock ρ.1.1.1.2).Y), ρ.1.1.2 j i y ≠ 0 → ρ.1.2 i → ρ.2 j) _ _ q101 :); have q104 := (fun (q103 : ShelfModel.Sample) => q0 (q5 (q10.run (q20.run q103))) _ _ (q21 q103) :); (Transfer.doneBase q20.stage _
        (Transfer.finish _ _ q102 q104) :) :); (Transfer.dischargeProof _ _ _ h _ q19 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type Hue) q107 :) :); (Transfer.discharge _ _ _ _ _ q9 q109 :) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q111 :);
        (Transfer.discharge _ _ _ _ _ q112 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q113 :)
      exact Transfer.doneClose _ _ q115); clear p a r s i march_sends h; intro p r s i h)
  refine ⟨r.gate _,fun z _ _ ne _ => ?_⟩
  obtain ⟨_,_,path,_⟩ := Recipe.edge ne
  exact ⟨path.dst.1.false,path.dst.2⟩

theorem march_square (j) (ne : i ≠ j) (hi : s.Pending i) (hj : s.Pending j) :
    (a.march r (s.push i 1) j).comp (a.march r s i) =
      (a.march r (s.push j 1) i).comp (a.march r s j) := by
  have hi' : (s.push j 1).Pending i := by
    (suffices q0 : ∀ (x14 : Hue), ∀ (x15 : Hue), (¬x14 = x15) → ∀ {x17 : Stage}, ∀ (x18 : Board x17), (x18.n x14 < Stage.full x17 x14) → @LT.lt ℕ _ (@Shape.n x17 (@Board.toShape x17 (@Board.push x17 x18 x15 (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) x14) (Stage.full x17 x14) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Hue) (q3 : Rep q1 i q2) => have q38 := (fun (q4 : ShelfModel.Sample → Hue) (q5 : Rep q1 j q4) => have q6 := (Transfer.tr_not _ _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q37 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), ¬q2 (q7.run i) = q4 (q7.run i)) => have q35 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q7.stage p q9) =>
          have q32 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → Board (q9 (q11.run i))) (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9
          (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q12 q14 q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q2 (q7.run (q11.run i))) q15 (Rep.reidx
          (Rep.reidx q3 q7) q11) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q16 :); have q31 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample), (q12 (q18.run i)).n (q2
          (q7.run (q11.run (q18.run i)))) < Stage.full (q9 (q11.run (q18.run i))) (q2 (q7.run (q11.run (q18.run i))))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run (q18.run i)))
          (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q10 q11) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ (fun i => q12 (q18.run i)) q20 (@Rep.reidx _ _ _ s q12 q13 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _
          (fun i => q4 (q7.run (q11.run (q18.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q11) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22 (@Transfer.tr_std q18.stage ℕ 1) :);
          have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s j 1) _ q23 :); have q25 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType
          ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
          (Scene.push s j 1) (fun i => ⟨PUnit.unit, q9 (q11.run (q18.run i))⟩) (fun i => Board.push (q12 (q18.run i)) (q4 (q7.run (q11.run (q18.run i)))) 1) q20 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _
          (fun i => q2 (q7.run (q11.run (q18.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q18) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q26 :); have q29 := (fun
          (q28 : ShelfModel.Sample) => q0 _ _ (q8 (q11.run (q18.run q28))) _ (q19 q28) :); have q30 := (Transfer.finish (Scene.Pending (Scene.push s j 1) i) _ q27 q29 :); (Transfer.doneBase q18.stage _ q30 :) :);
          (Transfer.dischargeProof _ _ _ hi _ q17 q31 :) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Board ρ.2) _ _ q33 :); (Transfer.discharge _ _ _ _ _ q34 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Stage) q35 :) :); (Transfer.dischargeProof _ _ _ ne _ q6 q37 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q40 :)
        exact Transfer.doneClose _ _ q42); clear p a r s i march_square j ne hi hj; intro i j ne p s hi); exact (push_pending 1 ne).mpr hi
  have hj' : (s.push i 1).Pending j := by
    (suffices q0 : ∀ (x15 : Hue), ∀ (x16 : Hue), (¬x15 = x16) → ∀ {x18 : Stage}, ∀ (x19 : Board x18), (x19.n x16 < Stage.full x18 x16) → @LT.lt ℕ _ (@Shape.n x18 (@Board.toShape x18 (@Board.push x18 x19 x15 (@OfNat.ofNat ℕ
       (nat_lit 1) One.toOfNat1))) x16) (Stage.full x18 x16) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Hue) (q3 : Rep q1 i q2) => have q38 := (fun (q4 : ShelfModel.Sample → Hue) (q5 : Rep q1 j q4) => have q6 := (Transfer.tr_not _ _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q37 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), ¬q2 (q7.run i) = q4 (q7.run i)) => have q35 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q7.stage p q9) =>
          have q32 := (fun (q11 : Reidx q7.stage) (q12 : (i : ShelfModel.Sample) → Board (q9 (q11.run i))) (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9
          (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ q12 q14 q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ (fun i => q4 (q7.run (q11.run i))) q15 (Rep.reidx
          (Rep.reidx q5 q7) q11) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q16 :); have q31 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample), (q12 (q18.run i)).n (q4
          (q7.run (q11.run (q18.run i)))) < Stage.full (q9 (q11.run (q18.run i))) (q4 (q7.run (q11.run (q18.run i))))) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q9 (q11.run (q18.run i)))
          (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q10 q11) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ s _ (fun i => q12 (q18.run i)) q20 (@Rep.reidx _ _ _ s q12 q13 q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _
          (fun i => q2 (q7.run (q11.run (q18.run i)))) q21 (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q11) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q22 (@Transfer.tr_std q18.stage ℕ 1) :);
          have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s i 1) _ q23 :); have q25 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.readType
          ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
          (Scene.push s i 1) (fun i => ⟨PUnit.unit, q9 (q11.run (q18.run i))⟩) (fun i => Board.push (q12 (q18.run i)) (q2 (q7.run (q11.run (q18.run i)))) 1) q20 q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _
          (fun i => q4 (q7.run (q11.run (q18.run i)))) q25 (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q11) q18) :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q26 :); have q29 := (fun
          (q28 : ShelfModel.Sample) => q0 _ _ (q8 (q11.run (q18.run q28))) _ (q19 q28) :); have q30 := (Transfer.finish (Scene.Pending (Scene.push s i 1) j) _ q27 q29 :); (Transfer.doneBase q18.stage _ q30 :) :);
          (Transfer.dischargeProof _ _ _ hj _ q17 q31 :) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Board ρ.2) _ _ q33 :); (Transfer.discharge _ _ _ _ _ q34 q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Stage) q35 :) :); (Transfer.dischargeProof _ _ _ ne _ q6 q37 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q40 :)
        exact Transfer.doneClose _ _ q42); clear p a r s i march_square j ne hi hj hi'; intro i j ne p s hj); exact (push_pending 1 (Ne.symm ne)).mpr hj
  rw [a.march_eq r _ _ hi, a.march_eq r _ _ hj, a.march_eq r _ _ hi', a.march_eq r _ _ hj']
  apply a.cross
  (suffices q0 : ∀ (x16 : Hue), ∀ (x17 : Hue), (¬x16 = x17) → ∀ {x19 : Stage}, ∀ (x20 : Board x19), ∀ (x21 : x20.n x16 < Stage.full x19 x16), ∀ (x22 : x20.n x17 < Stage.full x19 x17), ∀ (x23 : @LT.lt ℕ _ (@Shape.n x19 (@Board.toShape x19
     (@Board.push x19 x20 x17 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) x16) (Stage.full x19 x16)), ∀ (x24 : @LT.lt ℕ _ (@Shape.n x19 (@Board.toShape x19 (@Board.push x19 x20 x16 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) x17)
     (Stage.full x19 x17)), @Diamond x19 ({ s := x20, i := x16, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, x19⟩, x20⟩, x16⟩, x21⟩ }) ({ s := x20, i := x17, active := move._proof_1 ⟨⟨⟨⟨PUnit.unit, x19⟩, x20⟩, x17⟩, x22⟩ }) (@Step.mk x19
     (@Board.push x19 x20 x17 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x16 (@move._proof_1 (@Subtype.mk ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (@Sigma.mk
     ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) (@Sigma.mk ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (⟨PUnit.unit, x19⟩) (@Board.push x19 x20 x17 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) x16) x23))) (@Step.mk x19
     (@Board.push x19 x20 x16 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x17 (@move._proof_1 (@Subtype.mk ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (@Sigma.mk
     ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) (@Sigma.mk ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) (⟨PUnit.unit, x19⟩) (@Board.push x19 x20 x16 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) x17) x24))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := fixed Stage
      let q15 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q11 Transfer.Prog.empty p
      let q16 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q15
      let q36 := Scene.push s j 1
      let q49 := Scene.push s i 1
      let q74 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q16 q15 s
      let q75 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color q74 i
      have q84 := fun (q55 : ShelfModel.Stage) => have q82 := (fun (q56 : ShelfModel.Sample → Stage) (q57 : Rep q55 p q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ q56 (@Transfer.Prog.models_empty q55) q57 :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q58 :); have q81 := (fun (q60 : Reidx q55) (q61 : (i : ShelfModel.Sample) → Board (q56 (q60.run i))) (q62 : Rep q60.stage s q61) =>
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q56 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q57 q60) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        Board ρ.2) q16 _ s _ q61 q65 q62 :); have q79 := (fun (q63 : ShelfModel.Sample → Hue) (q64 : Rep q60.stage i q63) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ q63 q66 q64 :);
        have q68 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q67 :); have q78 := (fun (q69 : Reidx q60.stage) (q70 : ∀ (i : ShelfModel.Sample), (q61 (q69.run i)).n (q63 (q69.run i)) < Stage.full (q56
        (q60.run (q69.run i))) (q63 (q69.run i))) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q56 (q60.run (q69.run i))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q57 q60) q69) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ s _ (fun i => q61 (q69.run i)) q71 (Rep.reidx q62 q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q63 (q69.run i)) q72
        (Rep.reidx q64 q69) :); have q76 := (@Transfer.Prog.models_assumeProof q69.stage ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s i) q75 hi (fun i =>
        ⟨⟨⟨PUnit.unit, q56 (q60.run (q69.run i))⟩, q61 (q69.run i)⟩, q63 (q69.run i)⟩) q70 q73 :); have q77 := (Transfer.Prog.fits _ (fun ρ => Step ρ.1.1.1.2) (fun ρ => { s := ρ.1.1.2, i := ρ.1.2, active := ρ.2 }) _ (Steps p) _ q76
        (@Transfer.Prog.rep_readType _ _ _ q15 _ q71) :); (Transfer.doneBase q69.stage _ q77 :) :); (Transfer.dischargeProof _ _ _ hi _ q68 q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60.stage Type Hue) q79 :) :);
        (Transfer.discharge _ _ _ _ _ q59 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 Type Stage) q82 :)
      let q112 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color q74 j
      have q121 := fun (q93 : ShelfModel.Stage) => have q119 := (fun (q94 : ShelfModel.Sample → Stage) (q95 : Rep q93 p q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ q94
        (@Transfer.Prog.models_empty q93) q95 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q96 :); have q118 := (fun (q98 : Reidx q93) (q99 : (i : ShelfModel.Sample) → Board (q94 (q98.run i)))
        (q100 : Rep q98.stage s q99) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q94 (q98.run i)) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx q95 q98) :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ s _ q99 q103 q100 :); have q116 := (fun (q101 : ShelfModel.Sample → Hue) (q102 : Rep q98.stage j q101) => have q105 := (Transfer.Prog.models_push _ (fun ρ =>
        Hue) Color _ j _ q101 q104 q102 :); have q106 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q105 :); have q115 := (fun (q107 : Reidx q98.stage) (q108 : ∀ (i : ShelfModel.Sample), (q99
        (q107.run i)).n (q101 (q107.run i)) < Stage.full (q94 (q98.run (q107.run i))) (q101 (q107.run i))) => have q109 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q94 (q98.run (q107.run i)))
        (@Transfer.Prog.models_empty q107.stage) (Rep.reidx (Rep.reidx q95 q98) q107) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ s _ (fun i => q99 (q107.run i)) q109 (Rep.reidx q100 q107) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ (fun i => q101 (q107.run i)) q110 (Rep.reidx q102 q107) :); have q113 := (@Transfer.Prog.models_assumeProof q107.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s j) q112 hj (fun i => ⟨⟨⟨PUnit.unit, q94 (q98.run (q107.run i))⟩, q99 (q107.run i)⟩, q101
        (q107.run i)⟩) q108 q111 :); have q114 := (Transfer.Prog.fits _ (fun ρ => Step ρ.1.1.1.2) (fun ρ => { s := ρ.1.1.2, i := ρ.1.2, active := ρ.2 }) _ (Steps p) _ q113 (@Transfer.Prog.rep_readType _ _ _ q15 _ q109) :);
        (Transfer.doneBase q107.stage _ q114 :) :); (Transfer.dischargeProof _ _ _ hj _ q106 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98.stage Type Hue) q116 :) :); (Transfer.discharge _ _ _ _ _ q97 q118 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93 Type Stage) q119 :)
      let q146 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q16 q15 q36) i
      have q155 := fun (q127 : ShelfModel.Stage) => have q153 := (fun (q128 : ShelfModel.Sample → Stage) (q129 : Rep q127 p q128) => have q130 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ q128
        (@Transfer.Prog.models_empty q127) q129 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q130 :); have q152 := (fun (q132 : Reidx q127) (q133 : (i : ShelfModel.Sample) → Board (q128 (q132.run i)))
        (q134 : Rep q132.stage q36 q133) => have q137 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q128 (q132.run i)) (@Transfer.Prog.models_empty q132.stage) (Rep.reidx q129 q132) :);
        have q138 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ q36 _ q133 q137 q134 :); have q150 := (fun (q135 : ShelfModel.Sample → Hue) (q136 : Rep q132.stage i q135) => have q139 := (Transfer.Prog.models_push _ (fun ρ =>
        Hue) Color _ i _ q135 q138 q136 :); have q140 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q139 :); have q149 := (fun (q141 : Reidx q132.stage) (q142 : ∀ (i : ShelfModel.Sample), (q133
        (q141.run i)).n (q135 (q141.run i)) < Stage.full (q128 (q132.run (q141.run i))) (q135 (q141.run i))) => have q143 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q128 (q132.run (q141.run i)))
        (@Transfer.Prog.models_empty q141.stage) (Rep.reidx (Rep.reidx q129 q132) q141) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ q36 _ (fun i => q133 (q141.run i)) q143 (Rep.reidx q134 q141) :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q135 (q141.run i)) q144 (Rep.reidx q136 q141) :); have q147 := (@Transfer.Prog.models_assumeProof q141.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending q36 i) q146 hi' (fun i => ⟨⟨⟨PUnit.unit, q128 (q132.run (q141.run i))⟩, q133 (q141.run i)⟩, q135
        (q141.run i)⟩) q142 q145 :); have q148 := (Transfer.Prog.fits _ (fun ρ => Step ρ.1.1.1.2) (fun ρ => { s := ρ.1.1.2, i := ρ.1.2, active := ρ.2 }) _ (Steps p) _ q147 (@Transfer.Prog.rep_readType _ _ _ q15 _ q143) :);
        (Transfer.doneBase q141.stage _ q148 :) :); (Transfer.dischargeProof _ _ _ hi' _ q140 q149 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132.stage Type Hue) q150 :) :); (Transfer.discharge _ _ _ _ _ q131 q152 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q127 Type Stage) q153 :)
      let q185 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) (fun ρ => Hue) Color (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q16 q15 q49) j
      have q194 := fun (q166 : ShelfModel.Stage) => have q192 := (fun (q167 : ShelfModel.Sample → Stage) (q168 : Rep q166 p q167) => have q169 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ q167
        (@Transfer.Prog.models_empty q166) q168 :); have q170 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q169 :); have q191 := (fun (q171 : Reidx q166) (q172 : (i : ShelfModel.Sample) → Board (q167 (q171.run i)))
        (q173 : Rep q171.stage q49 q172) => have q176 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q167 (q171.run i)) (@Transfer.Prog.models_empty q171.stage) (Rep.reidx q168 q171) :);
        have q177 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ q49 _ q172 q176 q173 :); have q189 := (fun (q174 : ShelfModel.Sample → Hue) (q175 : Rep q171.stage j q174) => have q178 := (Transfer.Prog.models_push _ (fun ρ =>
        Hue) Color _ j _ q174 q177 q175 :); have q179 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q178 :); have q188 := (fun (q180 : Reidx q171.stage) (q181 : ∀ (i : ShelfModel.Sample), (q172
        (q180.run i)).n (q174 (q180.run i)) < Stage.full (q167 (q171.run (q180.run i))) (q174 (q180.run i))) => have q182 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q167 (q171.run (q180.run i)))
        (@Transfer.Prog.models_empty q180.stage) (Rep.reidx (Rep.reidx q168 q171) q180) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ q49 _ (fun i => q172 (q180.run i)) q182 (Rep.reidx q173 q180) :);
        have q184 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ (fun i => q174 (q180.run i)) q183 (Rep.reidx q175 q180) :); have q186 := (@Transfer.Prog.models_assumeProof q180.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending q49 j) q185 hj' (fun i => ⟨⟨⟨PUnit.unit, q167 (q171.run (q180.run i))⟩, q172 (q180.run i)⟩, q174
        (q180.run i)⟩) q181 q184 :); have q187 := (Transfer.Prog.fits _ (fun ρ => Step ρ.1.1.1.2) (fun ρ => { s := ρ.1.1.2, i := ρ.1.2, active := ρ.2 }) _ (Steps p) _ q186 (@Transfer.Prog.rep_readType _ _ _ q15 _ q182) :);
        (Transfer.doneBase q180.stage _ q187 :) :); (Transfer.dischargeProof _ _ _ hj' _ q179 q188 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q171.stage Type Hue) q189 :) :); (Transfer.discharge _ _ _ _ _ q170 q191 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q166 Type Stage) q192 :)
      have q221 := fun (q1 : ShelfModel.Stage) => have q219 := (fun (q2 : ShelfModel.Sample → Hue) (q3 : Rep q1 i q2) => have q217 := (fun (q4 : ShelfModel.Sample → Hue) (q5 : Rep q1 j q4) => have q6 := (Transfer.tr_not _ _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q5) :); have q216 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), ¬q2 (q7.run i) = q4 (q7.run i)) => have q214 := (fun (q9 : ShelfModel.Sample → Stage) (q10 : Rep q7.stage p q9) =>
        have q211 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Board (q9 (q12.run i))) (q14 : Rep q12.stage s q13) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q9 (q12.run i))
        (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q10 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ s _ q13 q17 q14 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q2
        (q7.run (q12.run i))) q18 (Rep.reidx (Rep.reidx q3 q7) q12) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q19 :); have q210 := (fun (q21 : Reidx q12.stage)
        (q22 : ∀ (i : ShelfModel.Sample), (q13 (q21.run i)).n (q2 (q7.run (q12.run (q21.run i)))) < Stage.full (q9 (q12.run (q21.run i))) (q2 (q7.run (q12.run (q21.run i))))) => have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        Stage) q11 _ p _ (fun i => q9 (q12.run (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx q10 q12) q21) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ s _ (fun i => q13
        (q21.run i)) q23 (Rep.reidx q14 q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ (fun i => q4 (q7.run (q12.run (q21.run i)))) q24 (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q12) q21) :);
        have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q25 :); have q209 := (fun (q27 : Reidx q21.stage) (q28 : ∀ (i : ShelfModel.Sample), (q13 (q21.run (q27.run i))).n (q4 (q7.run (q12.run
        (q21.run (q27.run i))))) < Stage.full (q9 (q12.run (q21.run (q27.run i)))) (q4 (q7.run (q12.run (q21.run (q27.run i)))))) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q12) q21) q27 :); have q30 := (Transfer.Prog.models_push _
        (fun ρ => Stage) q11 _ p _ (fun i => q9 (q12.run (q21.run (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) q29 :); have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q7) q12) q21) q27 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ s _ (fun i => q13 (q21.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q14 q21) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ (fun i =>
        q4 (q7.run (q12.run (q21.run (q27.run i))))) q32 q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q33 (@Transfer.tr_std q27.stage ℕ 1) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Scene.push._proof_1 p s j 1) _ q34 :); have q37 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q16 q15 q36 (fun i => ⟨PUnit.unit, q9 (q12.run (q21.run (q27.run i)))⟩) (fun i => Board.push
        (q13 (q21.run (q27.run i))) (q4 (q7.run (q12.run (q21.run (q27.run i))))) 1) q30 q35 :); have q38 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q21) q27 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Hue) Color _ i _ (fun i => q2 (q7.run (q12.run (q21.run (q27.run i))))) q37 q38 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q39 :); have q208 := (fun (q41 : Reidx q27.stage)
        (q42 : ∀ (i : ShelfModel.Sample), (Board.push (q13 (q21.run (q27.run (q41.run i)))) (q4 (q7.run (q12.run (q21.run (q27.run (q41.run i)))))) 1).n (q2 (q7.run (q12.run (q21.run (q27.run (q41.run i)))))) < Stage.full (q9 (q12.run
        (q21.run (q27.run (q41.run i))))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run i))))))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ (fun i => q9 (q12.run (q21.run (q27.run (q41.run i)))))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q29 q41) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q21) q27) q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Board ρ.2) q16 _ s _ (fun i => q13 (q21.run
        (q27.run (q41.run i)))) q43 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q2 (q7.run (q12.run (q21.run (q27.run (q41.run i)))))) q45 (Rep.reidx q38 q41) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q46 (@Transfer.tr_std q41.stage ℕ 1) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s i 1) _ q47 :);
        have q50 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q16 q15 q49 (fun i => ⟨PUnit.unit, q9 (q12.run (q21.run (q27.run (q41.run i))))⟩) (fun i => Board.push (q13 (q21.run (q27.run
        (q41.run i)))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run i)))))) 1) q43 q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ (fun i => q4 (q7.run (q12.run (q21.run (q27.run (q41.run i)))))) q50
        (@Rep.reidx _ _ _ j _ q31 q41) :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) _ _ q51 :); have q207 := (fun (q53 : Reidx q41.stage) (q54 : ∀ (i : ShelfModel.Sample), (Board.push (q13
        (q21.run (q27.run (q41.run (q53.run i))))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i))))))) 1).n (q4 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i))))))) < Stage.full (q9 (q12.run (q21.run (q27.run (q41.run
        (q53.run i)))))) (q4 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i)))))))) => have q86 := (fun (q85 : ShelfModel.Sample) => q22 (q27.run (q41.run (q53.run q85))) :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
        Stage) q11 _ p _ (fun i => q9 (q12.run (q21.run (q27.run (q41.run (q53.run i)))))) (@Transfer.Prog.models_empty q53.stage) (@Rep.reidx _ q11 _ p _ (Rep.reidx q29 q41) q53) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        Board ρ.2) q16 _ s _ (fun i => q13 (q21.run (q27.run (q41.run (q53.run i))))) q87 (Rep.reidx q44 q53) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q2 (q7.run (q12.run (q21.run (q27.run (q41.run
        (q53.run i))))))) q88 (Rep.reidx (Rep.reidx q38 q41) q53) :); have q90 := (@Transfer.Prog.models_assumeProof q53.stage ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2)
        (Scene.Pending s i) q75 hi (fun i => ⟨⟨⟨PUnit.unit, q9 (q12.run (q21.run (q27.run (q41.run (q53.run i)))))⟩, q13 (q21.run (q27.run (q41.run (q53.run i))))⟩, q2 (q7.run (q12.run (q21.run (q27.run (q41.run
        (q53.run i))))))⟩) q86 q89 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ q90 :); have q92 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q15
        (move hi) (fun i => ⟨PUnit.unit, q9 (q12.run (q21.run (q27.run (q41.run (q53.run i)))))⟩) (fun (x80 : ShelfModel.Sample) => @Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x80)))))) (q13 (q21.run (q27.run (q41.run
        (q53.run x80))))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x80))))))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) =>
        Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat
        (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x80))))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x80)))))) (q2 (@Reidx.run q1 q7 (@Reidx.run
        (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x80)))))))) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x80))))).2)) q87 q91 :); have q123 := (fun (q122 : ShelfModel.Sample) => q28 (q41.run (q53.run q122)) :); have q124 := (@Transfer.Prog.models_assumeProof q53.stage
        ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending s j) q112 hj (fun i => ⟨⟨⟨PUnit.unit, q9 (q12.run (q21.run (q27.run (q41.run (q53.run i)))))⟩, q13 (q21.run
        (q27.run (q41.run (q53.run i))))⟩, q4 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i))))))⟩) q123 (@Transfer.Prog.models_push _ _ _ _ q74 j _ _ q88 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ q31 q41) q53)) :);
        have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q121) _ q124 :); have q126 := (@Transfer.Prog.models_push q53.stage ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Step ρ.1.2) (Steps p)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q15 (move hi)) (move hj) (fun (x86 : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (⟨PUnit.unit, q9 (q12.run (q21.run
        (q27.run (q41.run (q53.run x86)))))⟩) (@Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x86)))))) (q13 (q21.run (q27.run (q41.run (q53.run x86))))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x86)))))))
        ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2))
        (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Stage) PUnit.unit (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x86))))))) (q13 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x86)))))) (q2 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x86)))))))) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x86))))).2))) (fun (x86 : ShelfModel.Sample) => @Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x86))))))
        (q13 (q21.run (q27.run (q41.run (q53.run x86))))) (q4 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x86))))))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) =>
        Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x86))))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x86)))))) (q4 (@Reidx.run q1 q7 (@Reidx.run
        (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x86)))))))) (q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x86)))).2)) q92 q125 :); have q157 := (fun (q156 : ShelfModel.Sample) => q42
        (q53.run q156) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ (fun i => q4 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i))))))) q88 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ q31 q41) q53) :);
        have q159 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q158 (@Transfer.tr_std q53.stage ℕ 1) :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s j 1) _ q159 :);
        have q161 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q16 q15 q36 (fun i => ⟨PUnit.unit, q9 (q12.run (q21.run (q27.run (q41.run (q53.run i)))))⟩) (fun i => Board.push (q13 (q21.run
        (q27.run (q41.run (q53.run i))))) (q4 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i))))))) 1) q87 q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ i _ (fun i => q2 (q7.run (q12.run (q21.run (q27.run
        (q41.run (q53.run i))))))) q161 (Rep.reidx (Rep.reidx q38 q41) q53) :); have q163 := (@Transfer.Prog.models_assumeProof q53.stage ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ =>
        ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending q36 i) q146 hi' (fun i => ⟨⟨⟨PUnit.unit, q9 (q12.run (q21.run (q27.run (q41.run (q53.run i)))))⟩, Board.push (q13 (q21.run (q27.run (q41.run (q53.run i))))) (q4 (q7.run (q12.run
        (q21.run (q27.run (q41.run (q53.run i))))))) 1⟩, q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i))))))⟩) q157 q162 :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q155) _ q163 :);
        have q165 := (@Transfer.Prog.models_push q53.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × Step ρ.1.2) (fun ρ => Step ρ.1.1.2) (Steps p) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Step ρ.1.2)
        (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q15 (move hi)) (move hj)) (move hi') (fun (x97 : ShelfModel.Sample) => @Sigma.mk ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Step ρ.1.2)
        (@Sigma.mk ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (⟨PUnit.unit, q9 (q12.run (q21.run (q27.run (q41.run (q53.run x97)))))⟩) (@Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x97)))))) (q13 (q21.run (q27.run (q41.run
        (q53.run x97))))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x97))))))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) =>
        Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat
        (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97))))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97)))))) (q2 (@Reidx.run q1 q7 (@Reidx.run
        (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97)))))))) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97))))).2))) (@Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x97)))))) (q13 (q21.run (q27.run (q41.run (q53.run x97))))) (q4 (q7.run (q12.run (q21.run (q27.run (q41.run
        (q53.run x97))))))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2)
        (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun
        (ρ : PUnit.{1}) => Stage) PUnit.unit (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97))))))) (q13 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97)))))) (q4 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97)))))))) (q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97)))).2))) (fun (x97 : ShelfModel.Sample) => @Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x97)))))) (Board.push (q13 (q21.run (q27.run (q41.run
        (q53.run x97))))) (q4 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x97))))))) 1) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x97))))))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q9 (@Reidx.run (@Reidx.stage q1 q7) q12
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97))))))) (@Board.push (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97)))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97))))) (q4
        (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97))))))) (@OfNat.ofNat Nat (nat_lit 1)
        (@One.toOfNat1 Nat Nat.instOne)))) (q2 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97)))))))) (q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x97))).2)) q126 q164 :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (@Scene.push._proof_1 p s i 1) _
        (@Transfer.Prog.models_push _ _ _ _ q75 _ _ _ q89 (@Transfer.tr_std q53.stage ℕ 1)) :); have q196 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Board ρ.2) q16 q15 q49 (fun i => ⟨PUnit.unit, q9 (q12.run
        (q21.run (q27.run (q41.run (q53.run i)))))⟩) (fun i => Board.push (q13 (q21.run (q27.run (q41.run (q53.run i))))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i))))))) 1) q87 q195 :);
        have q197 := (Transfer.Prog.models_push _ (fun ρ => Hue) Color _ j _ (fun i => q4 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i))))))) q196 (Rep.reidx (@Rep.reidx _ _ _ j _ q31 q41) q53) :);
        have q198 := (@Transfer.Prog.models_assumeProof q53.stage ((_ : (ρ : (_ : PUnit.{1}) × Stage) × Board ρ.2) × Hue) (fun ρ => ρ.1.2.n ρ.2 < Stage.full ρ.1.1.2 ρ.2) (Scene.Pending q49 j) q185 hj' (fun i => ⟨⟨⟨PUnit.unit, q9 (q12.run
        (q21.run (q27.run (q41.run (q53.run i)))))⟩, Board.push (q13 (q21.run (q27.run (q41.run (q53.run i))))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run i))))))) 1⟩, q4 (q7.run (q12.run (q21.run (q27.run (q41.run
        (q53.run i))))))⟩) q54 q197 :); have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q194) _ q198 :); have q200 := (@Transfer.Prog.models_push q53.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × Step ρ.1.2) × Step ρ.1.1.2) (fun ρ => Step ρ.1.1.1.2) (Steps p) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × Step ρ.1.2) (fun ρ => Step ρ.1.1.2)
        (Steps p) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (Steps p) q15 (move hi)) (move hj)) (move hi')) (move hj')
        (fun (x105 : ShelfModel.Sample) => @Sigma.mk ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) × Step ρ.1.2) (fun ρ => Step ρ.1.1.2) (@Sigma.mk ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Step ρ.1.2) (@Sigma.mk
        ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (⟨PUnit.unit, q9 (q12.run (q21.run (q27.run (q41.run (q53.run x105)))))⟩) (@Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x105)))))) (q13 (q21.run (q27.run (q41.run
        (q53.run x105))))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x105))))))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) =>
        Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat
        (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105)))))) (q2 (@Reidx.run q1 q7 (@Reidx.run
        (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105)))))))) (q22 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))))).2))) (@Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x105)))))) (q13 (q21.run (q27.run (q41.run (q53.run x105))))) (q4 (q7.run (q12.run (q21.run (q27.run (q41.run
        (q53.run x105))))))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2)
        (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun
        (ρ : PUnit.{1}) => Stage) PUnit.unit (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))))))) (q13 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105)))))) (q4 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105)))))))) (q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105)))).2))) (@Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x105)))))) (Board.push (q13 (q21.run (q27.run (q41.run (q53.run x105))))) (q4 (q7.run (q12.run
        (q21.run (q27.run (q41.run (q53.run x105))))))) 1) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x105))))))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) =>
        Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))))))) (@Board.push (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105)))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))))) (q4 (@Reidx.run q1 q7 (@Reidx.run
        (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne))))
        (q2 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105)))))))) (q42 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))).2))) (fun (x105 : ShelfModel.Sample) => @Step.mk (q9 (q12.run (q21.run (q27.run (q41.run (q53.run x105)))))) (Board.push (q13 (q21.run (q27.run
        (q41.run (q53.run x105))))) (q2 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x105))))))) 1) (q4 (q7.run (q12.run (q21.run (q27.run (q41.run (q53.run x105))))))) ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) =>
        Hue) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) => Hue) => @LT.lt Nat instLTNat (@Shape.n ρ.1.1.2 (@Board.toShape ρ.1.1.2 ρ.1.2) ρ.2) (Stage.full ρ.1.1.2 ρ.2)) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) =>
        Board ρ.2) => Hue) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Stage) => Board ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Stage) PUnit.unit (q9 (@Reidx.run
        (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))))))) (@Board.push (q9 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105)))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))))) (q2 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q4 (@Reidx.run q1 q7 (@Reidx.run (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q21 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q21) q27) q41) q53 x105)))))))) (q54 x105)).2)) q165 q199 :); have q201 := (Transfer.Prog.tr_readProp _ (fun ρ => Diamond ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q200 :);
        have q205 := (fun (q202 : ShelfModel.Sample) => have q203 := (q8 (q12.run (q21.run (q27.run (q41.run (q53.run q202))))) :); (q0 _ _ q203 _ (q22 (q27.run (q41.run (q53.run q202)))) (q28 (q41.run (q53.run q202))) (q42 (q53.run q202))
        (q54 q202) :) :); (Transfer.doneBase q53.stage _ (Transfer.finish _ _ q201 q205) :) :); (Transfer.dischargeProof _ _ _ hj' _ q52 q207 :) :); (Transfer.dischargeProof _ _ _ hi' _ q40 q208 :) :);
        (Transfer.dischargeProof _ _ _ hj _ q26 q209 :) :); (Transfer.dischargeProof _ _ _ hi _ q20 q210 :) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Stage) q11 _ p _ q9 (@Transfer.Prog.models_empty q7.stage) q10 :);
        have q213 := (Transfer.Prog.rep_readType _ (fun ρ => Board ρ.2) _ _ q212 :); (Transfer.discharge _ _ _ _ _ q213 q211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type Stage) q214 :) :);
        (Transfer.dischargeProof _ _ _ ne _ q6 q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q217 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Hue) q219 :)
      exact Transfer.doneClose _ _ q221); clear p a r s i march_square j ne hi hj hi' hj'; intro i j ne p s hi hj hi' hj')
  exact Diamond.make (f:=⟨s,i,hi⟩) (g:=⟨s,j,hj⟩) rfl ne

end Console
end OAI.NumberTheory.EllipticRank.Geo
