-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Grid

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

abbrev Pitch := (grid receipt).index
abbrev weight := (grid receipt).weight

scoped instance : G.Small Pitch :=
  inferInstanceAs (G.Small (grid G).index)

def off : Bit := std false
def onBit : Bit := std true
theorem off_ne : onBit ≠ off := by (suffices q0 : ¬true = false from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q1 := @Transfer.tr_std ShelfModel.Stage.first Bool true
                                       have q2 := @Transfer.tr_std ShelfModel.Stage.first Bool false
                                       have q3 := Transfer.tr_not _ _ (Transfer.tr_eq _ _ onBit off _ _ q1 q2)
                                       exact Transfer.finish _ _ q3 (fun (q4 : ShelfModel.Sample) => q0))); decide

abbrev Slot := Pitch ×ᵢ Bit

open Classical in
/-- Threshold: slots with bit `off` address the score grid;
the other slots address above-grid. -/
def level (s : Slot) :=
  if isnd s = off then weight (ifst s) else certRadius + 1

/-- Table index. -/
abbrev Note (p : Concert) := (Pad p ×ᵢ Track p) ×ᵢ Slot

scoped instance : Testable Pitch := Scale.Small.testable receipt Pitch

def set (t : ℝˢ) : Slot :=
  if h : t ≤ (grid receipt).hi then
    ipair (isub _ (HFinset.mem_pred.mpr (Grain.ceil_mem h))) off
  else ipair Classical.ofNonempty onBit

theorem legal_set : Legal set := by unfold set; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (fixed ℝ)) (a : Plot x) => plot_dite (Transfer.Prog.plot_readProp
                                      ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ)
                                      (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (legal_auto Transfer.Prog.empty J) ‹Plot x›) (legal_auto (Grain.hi (grid receipt)) J))) (plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                      (↑J_1 ⟶ᵢ ↑J)) (x_1 : ∀ (j : NSA.Obj.El ↑J_1), x (ieval r j) ≤ Grain.hi (grid receipt)) (a : Plot x_1) => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun
                                      (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => ρ.1.1.1.2 × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) => (ρ.1.2, ρ.2))
                                      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) => ρ.1.2) (Transfer.Prog.plot_push
                                      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type)
                                      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pitch) Bit) J_1)
                                      (Transfer.Prog.plot_read { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × ρ.1.2 // ρ.1.2 ρ.2 } (fun (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × ρ.1.2 // ρ.1.2 ρ.2 }) =>
                                      Subtype ρ.1.1.2) (fun (ρ : { ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × ρ.1.2 // ρ.1.2 ρ.2 }) => ⟨ρ.1.2, isub._proof_1 ρ⟩) (Transfer.Prog.plot_assumeProof
                                      ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × ρ.1.2) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × ρ.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                      ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun
                                      (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred
                                      (grid receipt).points)) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × Finset ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × Finset ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × Finset ℝ) =>
                                      Grain.low ({x ∈ ρ.2 | ρ.1.2 ≤ x})) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => Finset ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
                                      (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto (grid receipt).points J_1))))))) (legal_auto off J_1)))
                                      (plot_fun fun
  (J_1 : Probe) (r : NSA.Obj.El (↑J_1 ⟶ᵢ ↑J)) (x_1 : ∀ (j : NSA.Obj.El ↑J_1), ¬x (ieval r j) ≤ Grain.hi (grid receipt)) (a : Plot x_1) => legal_auto (ipair Classical.ofNonempty onBit) J_1)

theorem level_set {X : V.Flag} (g : X.On (grid G)) (t) :
    X.cut (level (set t)) = X.cut t := by
  unfold set
  split
  next h =>
    simp only [level,isnd_ipair,↓reduceIte,ifst_ipair,weight,Grain.weight,ival_isub]
    exact g.ceil h
  next h =>
    simp only [level,isnd_ipair,off_ne,↓reduceIte]
    rw [g.high (by rw [mesh.hi]; exact lt_add_one _),g.high (not_le.mp h)]

/- Cuts of decoded flags: bit-zero Slots open at their pitch. -/
open Classical in
def ink (u : Note p → V.Sub) (v : Pad p) (l : Track p) (t : ℝˢ) : V.Sub :=
  if play v = tempZero p.I then (0 : V.Flag).cut t
  else if t ≤ -certRadius then ⊤
  else ⋁ₕ i : Pitch, (if t ≤ weight i then u (ipair (ipair v l) (ipair i off)) else ⊥)

theorem legal_ink : Legal (@ink p G _ k C) := by unfold ink; exact fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x => (NSA.Obj.El (Note p) → Obj.Sub x) → NSA.Obj.El (Pad p) → NSA.Obj.El (Track p) → NSA.Obj.El (fixed ℝ) → Obj.Sub x)
                                                   fun J r x a => plot_fun (α := fun i => NSA.Obj.El (Note p) → Obj.Sub (x i)) (β := fun i x_1 => NSA.Obj.El (Pad p) → NSA.Obj.El (Track p) → NSA.Obj.El (fixed ℝ) → Obj.Sub (x i))
                                                   fun J_1 r x_1 a => plot_fun (α := fun i => NSA.Obj.El (Pad p)) (β := fun i x_2 => NSA.Obj.El (Track p) → NSA.Obj.El (fixed ℝ) → Obj.Sub (x (ieval r i))) fun J_2 r_1 x_2 a => plot_fun
                                                   (α := fun i => NSA.Obj.El (Track p)) (β := fun i x_3 => NSA.Obj.El (fixed ℝ) → Obj.Sub (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a => plot_fun (α := fun i => NSA.Obj.El (fixed ℝ))
                                                   (β := fun i x_4 => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 i))))) fun J_4 r_3 x_4 a => @plot_ite _ (fun i => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) _ _ (fun i =>
                                                   play (x_2 (ieval r_2 (ieval r_3 i))) = tempZero p.I) (fun i => Classical.propDecidable (play (x_2 (ieval r_2 (ieval r_3 i))) = tempZero p.I)) _ _ (Plot.app (α := fun i => NSA.Obj.El
  (Temp p.I)) (β := fun i x => Prop) (f := fun i y => play (x_2 (ieval r_2 (ieval r_3 i))) = y) (Plot.app (α := fun i => NSA.Obj.El (Temp p.I)) (β := fun i x => NSA.Obj.El (Temp p.I) → Prop) (f := fun i x y => x = y) (Plot.app
  (α := fun i => Obj) (β := fun i x => NSA.Obj.El x → NSA.Obj.El x → Prop) (f := fun x A x_5 y => x_5 = y) (legal_internal_eq J_4) (legal_auto (Temp p.I) J_4)) (x := fun i => play (x_2 (ieval r_2 (ieval r_3 i)))) (plot_opack
  (legal_auto p.I J_4) (legal_auto (fixed ℝ) J_4) (plot_fun (α := fun i => NSA.Obj.El p.I) (β := fun i x => NSA.Obj.El (fixed ℝ)) fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => HAdd.hAdd
  (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (-limit)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
  (fun ρ => ℝ) (fun ρ => HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
  ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (count + 1)) J) (Plot.app (α := fun i => NSA.Obj.El p.I) (β := fun i x =>
  NSA.Obj.El Key) (f := fun i => ieval (x_2 (ieval r_2 (ieval r_3 (ieval r i))))) (Plot.app (α := fun i => NSA.Obj.El (p.I ⟶ᵢ Key)) (β := fun i x => NSA.Obj.El p.I → NSA.Obj.El Key) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El
                                                            (p.I ⟶ᵢ x) → NSA.Obj.El p.I → NSA.Obj.El x) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El (x ⟶ᵢ B) → NSA.Obj.El x → NSA.Obj.El B) (legal_ieval J) (legal_auto p.I J)) (legal_auto Key J)) (x := fun i => x_2 (ieval r_2 (ieval r_3 (ieval r i)))) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El (Pad p)) (T := internalSpace Dyn) (f := fun x => x_2) (Plot.asLegal (α := fun i => NSA.Obj.El (Pad p)) ‹Plot (α := fun i => NSA.Obj.El (Pad p)) (S := internalSpace Dyn) x_2› J) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r J) (plot_id J)))))) (x := fun i => x i) ‹Plot (α := fun i => NSA.Obj.El p.I) (S := internalSpace Dyn) x›)))))) (legal_auto step J))))))) (x := fun i => tempZero p.I) (legal_auto (tempZero p.I) J_4)) (Plot.app (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x_5 => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => Obj.Flag (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x_5 => NSA.Obj.El (fixed ℝ) → Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Obj.Flag x → NSA.Obj.El (fixed ℝ) → Obj.Sub x) (Flag.legal_cut J_4) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x_5 => x) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (α := fun i => HX.Obj C) (β := fun i => Obj.Flag) (Flag.legal_zero J_4) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x_5 => x) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4)
                                                            (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3)
                                                              (legal_ieval_const r_3 J_4) (plot_id J_4)))))))) (x := fun i => x_4 i) ‹Plot (α := fun i => NSA.Obj.El (fixed ℝ)) (S := internalSpace Dyn) x_4›) (plot_ite (α := fun i => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (c := fun i => x_4 i ≤ -certRadius) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => LE.le (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_4) ‹Plot (α := fun i => NSA.Obj.El (fixed ℝ)) (S := internalSpace Dyn) x_4›) (legal_auto (-certRadius) J_4))) (Plot.app (α := fun i => HX.Obj C) (β := fun i => Obj.Sub) (Sub.legal_top J_4) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x_5 => x) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (α := fun i => NSA.Obj.El Pitch → Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (β := fun i x_5 => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (f := fun i => @Sub.join _ _ _ _ (@instSmallPitch _ ‹Big G›) _) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => (NSA.Obj.El Pitch → Obj.Sub x) → Obj.Sub x) (f := fun i => @Sub.join _ _ _ _ (@instSmallPitch _ ‹Big G›)) (Plot.app (α := fun i => Scale.Small G Pitch) (β := fun i x => {X : HX.Obj C} → (NSA.Obj.El Pitch → Obj.Sub X) → Obj.Sub X) (Plot.app (α := fun i => Obj) (β := fun i x => [Scale.Small G x] → {X : HX.Obj C} → (NSA.Obj.El x → Obj.Sub X) → Obj.Sub X) (Sub.legal_join J_4) (legal_auto Pitch J_4)) (x := fun i => @instSmallPitch _ ‹Big G›) (plot_proof (p := fun i => Scale.Small G Pitch) fun i => @instSmallPitch _ ‹Big G›)) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C) (T := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x_5 => x) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x› J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_1)
  (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2)
    (legal_ieval_const r_2 J_4) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_4)
    (plot_id J_4))))))) (x := fun i i_1 => if x_4 i ≤ weight i_1 then x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))) (ipair (ipair (x_2 (ieval r_2 (ieval r_3 i))) (x_3 (ieval r_3 i))) (ipair i_1 off)) else ⊥) (plot_fun (α := fun i => NSA.Obj.El Pitch) (β := fun i x_5 => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) fun J_5 r_4 x_5 a => plot_ite (α := fun i => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (c := fun i => x_4 (ieval r_4 i) ≤ weight (x_5 i)) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => LE.le (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El (fixed ℝ)) (T := internalSpace Dyn) (f := fun x => x_4) (Plot.asLegal (α := fun i => NSA.Obj.El (fixed ℝ)) ‹Plot (α := fun i => NSA.Obj.El (fixed ℝ)) (S := internalSpace Dyn) x_4› J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype (α := ρ.1.2) ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype (α := ρ.1.2) ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred (grid receipt).points)) J_5) ‹Plot (α := fun i => NSA.Obj.El Pitch) (S := internalSpace Dyn) x_5›)))) (Plot.app (α := fun i => NSA.Obj.El (Note p)) (β := fun i x_6 => Obj.Sub (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (T := C.zoneSpace) (f := fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x_6 => NSA.Obj.El (Note p) → Obj.Sub (x (ieval r x_6))) (T := Space.hom (internalSpace Dyn) C.zoneSpace) (f := fun x => x_1) (Plot.asLegal (α := fun i => NSA.Obj.El (Note p) → Obj.Sub (x (ieval r i))) ‹Plot (α := fun i => NSA.Obj.El (Note p) → Obj.Sub (x (ieval r i))) (S := Space.hom (internalSpace Dyn) C.zoneSpace) x_1› J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i =>
  NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (x := fun i => ipair (ipair (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) (x_3 (ieval r_3 (ieval r_4 i)))) (ipair (x_5 i) off)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p ×ᵢ Track p)) Slot) J_5) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p)) (Track p)) J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El (Pad p)) (T := internalSpace Dyn) (f := fun x => x_2) (Plot.asLegal (α := fun i => NSA.Obj.El (Pad p)) ‹Plot (α := fun i => NSA.Obj.El (Pad p)) (S := internalSpace Dyn) x_2› J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El (Track p)) (T := internalSpace Dyn) (f := fun x => x_3) (Plot.asLegal (α := fun i => NSA.Obj.El (Track p)) ‹Plot (α := fun i => NSA.Obj.El (Track p)) (S := internalSpace Dyn) x_3› J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pitch) Bit) J_5) ‹Plot (α := fun i => NSA.Obj.El Pitch) (S := internalSpace Dyn) x_5›) (legal_auto off J_5)))))) (Plot.app
  (α := fun i => HX.Obj C) (β := fun i => Obj.Sub) (Sub.legal_bot J_5) (x := fun i => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C) (T := Space.prod
    (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) (f := fun x_6 => x) (Plot.asLegal (α := fun i => HX.Obj C) ‹Plot (α := fun i => HX.Obj C) (S := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)) x› J_5)
    (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_5) (Plot.app (α := fun i =>
    NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_5) (Plot.app (α := fun i => NSA.Obj.El ↑J_5)
    (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_5) (plot_id J_5)))))))))))

variable {u : Note p → V.Sub}

theorem grained_ink (lu : Legal u) (v l) :
    Grained (ink u v l) (grid G) := by
  have bm : -certRadius ∈ grid G := (mesh (G:=G)).lo ▸ (grid G).lo_mem
  unfold ink
  by_cases z : play v = tempZero p.I
  · simp only [z,if_true]; exact Flag.on_zero grid_zero
  simp only [if_neg z]
  constructor
  · intro t s k
    split
    next h => rw [if_pos (k _ bm h)]
    split
    · exact le_top
    refine Sub.join_mono (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ =>
                                     ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ))
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred (grid receipt).points)) J) ‹Plot x›)))) (Plot.app (lu J) (Transfer.Prog.plot_read
                                     ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
                                     (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Pad p ×ᵢ Track p) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                     (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p ×ᵢ Track p)) Slot) (ipair v l)) J) (Transfer.Prog.plot_read
                                     ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
                                     (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pitch) Bit) J) ‹Plot x›) (legal_auto off J)))))) (legal_auto ⊥ J)) ?_
    intro i
    split
    next h => rw [if_pos (k (weight i) (Grain.weight_mem (s:=grid G) i) h)]
    exact bot_le
  · intro t k; exact if_pos (k _ bm)
  · intro t k
    rw [if_neg (not_le.mpr (k _ bm)),eq_bot_iff]
    refine Sub.join_le (hU := by exact fun I => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2)
                                   (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ))
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred (grid receipt).points)) J) ‹Plot x›)))) (Plot.app (lu J) (Transfer.Prog.plot_read
                                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
                                   (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Pad p ×ᵢ Track p) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                   (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p ×ᵢ Track p)) Slot) (ipair v l)) J) (Transfer.Prog.plot_read
                                   ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
                                   (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pitch) Bit) J) ‹Plot x›) (legal_auto off J)))))) (legal_auto ⊥ J)) ?_
    intro i
    rw [if_neg (not_le.mpr (k (weight i) (Grain.weight_mem (s:=grid G) i)))]

open Classical in
/-- Decode a legal table as flags. Join at-or-above-threshold entries
of the table, except where we prescribe the cut (see `ink`). -/
def decode (w : Note p → V.Sub) (v : Pad p) (l : Track p) : V.Flag :=
  if h : Legal w then Flag.make (l := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_ink I) (legal_auto V I)) (h I)) (legal_auto v I)) (legal_auto l I)) _ _ (grained_ink h v l)
  else 0

theorem legal_decode : Legal (@decode p G _ k C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (Note p) → Obj.Sub (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → NSA.Obj.El
    (Pad p)), Plot x_2 → ∀ (x_3 : NSA.Obj.El ↑I → NSA.Obj.El (Track p)), Plot x_3 → Plot fun i => decode (x_1 i) (x_2 i) (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun
    fun J_3 r_2 x_3 a => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2)
    (fun j => x_2 (ieval r_2 j)) (Plot.reindex ‹Plot x_2› r_2) x_3 ‹Plot x_3›
  refine fun J W lw x lx v lv t lt => (?_ : Plot fun i => decode (x i) (v i) (t i))
  simp only [decode,dif_pos (lx.legal _)]
  exact Plot.app
          (Plot.app
            (Plot.app (Plot.app (Plot.app (Flag.legal_make J) lw) (legal_auto (grid G) J))
              (Plot.app (Plot.app (Plot.app (Plot.app (legal_ink J) lw) lx) lv) lt))
            (plot_proof fun (i : NSA.Obj.El ↑J) => grained_ink (Plot.legal lx i) (v i) (t i)))
          (plot_proof fun (i : NSA.Obj.El ↑J) =>
            (fun {p : Concert} {G : Scale} [Big G] {k : Sig G} {C : HX G k} {V : HX.Obj C}
                  (w : NSA.Obj.El (Note p) → Obj.Sub V) (v : NSA.Obj.El (Pad p)) (l : NSA.Obj.El (Track p))
                  (h : Legal w) (I : Probe) =>
                Plot.app
                  (Plot.app (Plot.app (Plot.app (legal_ink I) (legal_auto V I)) (h I)) (legal_auto v I))
                  (legal_auto l I))
              (x i) (v i) (t i) (Plot.legal lx i))

theorem decode_grid (lu : Legal u) (v l) : (decode u v l).On (grid G) := by
  rw [decode,dif_pos lu]; exact Flag.make_on ..

theorem decode_cut (lu : Legal u) (v l t) :
    (decode u v l).cut t = ink u v l t := by rw [decode,dif_pos lu]; rfl

theorem decode_zero (lu : Legal u) {v} (z : play v = tempZero p.I) (l) :
    decode u v l = 0 := by
  ext1 t; rw [decode_cut lu,ink,if_pos z]

/-- Flags indexed by grid temperature and lane. -/
abbrev Sheet (p : Concert) (V : C.Obj) := Pad p → Track p → V.Flag

/-- Tabulate cuts. -/
def encode (X : Sheet p V) (j : Note p) : V.Sub :=
  (X (ifst (ifst j)) (isnd (ifst j))).cut (level (isnd j))

omit [Big G] in
theorem legal_encode : Legal (@encode p G k C) := by unfold encode; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Flag.legal_cut J_2) (Plot.app
                                                       (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                                                       (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                                                       (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p)) (Track p)) J_2) (Transfer.Prog.plot_read
                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                       (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                       (GermKit.U.standard Type) Transfer.Prog.empty (Pad p ×ᵢ Track p)) Slot) J_2) ‹Plot x_2›))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
                                                       ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                       (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p)) (Track p)) J_2) (Transfer.Prog.plot_read
                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2)
                                                       (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                       (GermKit.U.standard Type) Transfer.Prog.empty (Pad p ×ᵢ Track p)) Slot) J_2) ‹Plot x_2›)))))) (plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J_2) (legal_auto Bit J_2))
  (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pitch) Bit) J_2) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
     (Pad p ×ᵢ Track p)) Slot) J_2) ‹Plot x_2›))))) (legal_auto off J_2)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred (grid receipt).points)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index (grid receipt))) Bit) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p ×ᵢ Track p)) Slot) J_2) ‹Plot x_2›)))))) (legal_auto (certRadius + 1) J_2))

/-- Tabulate after decoding. -/
def emit (w : Note p → V.Sub) := encode (decode w)
theorem legal_emit : Legal (@emit p G _ k C) := by unfold emit; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_encode J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                     (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_decode J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)

theorem id_decode {X : Sheet p V}
    (on_grid : ∀ v l, (X v l).On (grid G))
    (zero : ∀ v l, play v = tempZero p.I → X v l = 0) (lx : Legal X) :
    decode (encode X) = X := by
  funext v l
  by_cases z : play v = tempZero p.I
  · rw [decode_zero (by exact fun I => Plot.app (Plot.app (legal_encode I) (legal_auto V I)) (lx I)) z,zero v l z]
  have lu : Legal (encode X) := by exact fun I => Plot.app (Plot.app (legal_encode I) (legal_auto V I)) (lx I)
  suffices h : ∀ a ∈ grid G, (decode (encode X) v l).cut a = (X v l).cut a from
    le_antisymm ((decode_grid lu v l).le_of (fun a ha => (h a ha).le))
      ((on_grid v l).le_of (fun a ha => (h a ha).ge))
  intro a ha
  rw [decode_cut lu,ink,if_neg z]
  split
  next h => rw [(on_grid v l).low (by rw [mesh.lo]; exact h)]
  simp only [encode,ifst_ipair,isnd_ipair,level,↓reduceIte]
  apply le_antisymm
  · refine Sub.join_le (hU := by exact fun I => plot_fun fun J r x a_1 => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty a) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2)
                                   (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ))
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred (grid receipt).points)) J) ‹Plot x›)))) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J)
                                   (legal_auto V J)) (legal_auto (X v l) J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                                   ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                   Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred (grid receipt).points)) J) ‹Plot x›))) (legal_auto ⊥ J)) ?_
    intro i; split
    next h => exact (X v l).antitone h
    exact bot_le
  · obtain ⟨i,e⟩ := Grain.exists_weight_eq ha
    refine le_trans ?_ (Sub.le_join _ (i : Pitch))
    rw [show weight i = a from e,if_pos le_rfl]

def choose (v : Pad p) (l : Track p) (a : ℝˢ) : Note p :=
  ipair (ipair v l) (set a)

theorem legal_choose : Legal (@choose p) := by unfold choose; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Transfer.Prog.plot_read
                                                 ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
  (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p ×ᵢ Track p)) Slot) J_2) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (Pad p)) (Track p)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (legal_set J_2) ‹Plot x_2›))

/-- Every cut addressed. -/
theorem key_emit (lu : Legal u) (v l a) :
    emit u (choose v l a) = (decode u v l).cut a := by
  simp only [emit,encode,choose,ifst_ipair,isnd_ipair]
  exact level_set (decode_grid lu v l) _
