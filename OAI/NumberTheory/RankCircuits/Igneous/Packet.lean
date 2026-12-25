-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Act
-- OAI.NumberTheory.EllipticRank: pointed payload quotient instead of all permutations
-- (and extra spare signals).
public import OAI.NumberTheory.RankCircuits.HGrid
public import OAI.NumberTheory.RankCircuits.HZMod
public import OAI.NumberTheory.RankCircuits.Igneous.Deck
public import OAI.NumberTheory.RankCircuits.HPerm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open EC NSA Growth ScaleSeq

namespace Rack

variable {E : Env}

-- Ensure Fintype over bits.
scoped instance radixNeZero (E : EC.Base) : NeZero E.ℓ := ⟨E.ell.prop.pos.ne'⟩

variable (r : Rack) (u : Job E)

/-- Marker torus block. -/
abbrev Marks := r.Marker → ZMod u.d

/-- Bits block. -/
abbrev Bits (r : Rack) (E : Env) := r.Bit → ZMod E.ℓ

/-- Row letter type at level i. -/
abbrev Letter (i : r.Level) := Grid (r.side u i)

/-- Slot signals. -/
abbrev Letters := (row : r.Row) → r.Letter u row.1

/-- Deck reservoir letter. -/
abbrev Dummy := ZMod (r.step u ^ 48)

abbrev Soundings := Fin r.radio.echoes → ZMod u.d

abbrev Annex := r.Marks u × r.Soundings u

/-- Packet probability space. -/
abbrev Packet := r.Marks u × r.Bits E × r.Letters u × r.Dummy u × r.Annex u

example : Finite (r.Packet u) := by infer_instance

abbrev Registry := r.Axis → Grid u.d
namespace Radio

/-- Dirty PIR scratch. -/
abbrev Dirt := Fin (2^r.radio.dirty)

/-- Ticket for sampling a channel. -/
abbrev Coin := Fin (2^r.radio.flips)

/-- Bank of coupons (4 tickets each). -/
abbrev Bank := Fin r.radio.slips → ((Coin r × Coin r) × (Coin r × Coin r))

/-- Single packet with channel bank. -/
abbrev Feed := r.Packet u × Bank r

/-- Source for AEP. Includes main packet and auxiliary copies. -/
abbrev Feedstock := Feed r u × (Fin r.radio.rooms → Feed r u)

def wordLength : ℕ :=
  ⌈(r.radio.aepBatch : ℝ) * (Real.log (Nat.card (Feedstock r u)) / Real.log 2)
    + Real.sqrt r.radio.aepBatch⌉₊

abbrev Button := Fin (wordLength r u)

abbrev Blob := Button r u → Bool

/-- XTR lanes per actor shift. -/
abbrev Reel := Fin r.radio.replicas → Blob r u × Bool

open Equiv

/-- Packet recoding on distinguished feed. -/
def feed : Perm (r.Packet u) →* Perm (Feedstock r u) where
  toFun p := prodCongr (prodCongr p (Equiv.refl _)) (Equiv.refl _)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

def repeater : Perm (Blob r u) →* Perm (Reel r u) where
  toFun p := arrowCongr (Equiv.refl _) (prodCongr p (Equiv.refl _))
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

def encode : Perm (Feedstock r u) →* Perm (Blob r u) :=
  XTR.AEP.act _ _ r.radio.aepBatch

end Radio
open Radio

/-- Env cell pointed payload (scratch and XTR lane). -/
def Pod := Dirt r × Reel r u

instance : Finite (r.Pod u) := by unfold Pod; infer_instance
instance : Nonempty (r.Pod u) := by unfold Pod; infer_instance

def radioIn : Equiv.Perm (Reel r u) →* Equiv.Perm (r.Pod u) where
  toFun p := Equiv.prodCongr (Equiv.refl _) p
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

variable {r u} in
/-- Packet action on payload. -/
def hearPod : Equiv.Perm (r.Packet u) →* Equiv.Perm (r.Pod u) :=
  (radioIn r u).comp ((repeater r u).comp ((encode r u).comp (feed r u)))

/-- Register action's lane block (independent of frame etc.). -/
abbrev Cell := r.Registry u × r.Pod u

variable {r u}

/-- Column multiplier at given packet signals. -/
def signal (t : r.Marks u) (b : r.Bits E) : r.Col → ℤ
  | .inl k => (t k).val
  | .inr j => (b j).val

variable (r u) in
/-- Resolution chop. -/
def chop (i : r.Level) : Grid u.d →+ r.Letter u i where
  toFun p := ⟨r.cut u i • (p : Pt), by
    change r.side u i • (r.cut u i • (p : Pt)) = 0
    rw [← mul_smul, Rack.side_cut, Grid.val_killed]⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' _ _ := Subtype.ext (smul_add _ _ _)

/-- Modulated shift. -/
def modulate (t : r.Marks u) (b : r.Bits E) : r.Registry u →+ r.Letters u where
  toFun ρ row := r.chop u row.1 (∑ c, signal t b c • ρ (row, c))
  map_zero' := by funext row; simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, map_zero]
  map_add' := by intros; funext row; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, map_add]

def advance (ρ : r.Registry u) : Equiv.Perm (r.Packet u) where
  toFun
    | (t,b,x,d,s) => (t,b,x + modulate t b ρ,d,s)
  invFun
    | (t,b,x,d,s) => (t,b,x - modulate t b ρ,d,s)
  left_inv := by rintro ⟨t,b,x,d,s⟩; simp
  right_inv := by rintro ⟨t,b,x,d,s⟩; simp

theorem advance_add (ρ σ : r.Registry u) :
    advance (ρ + σ) = advance ρ * advance σ := by
  apply Equiv.ext
  rintro ⟨t,b,x,d,s⟩
  simp [advance, add_assoc, add_comm (modulate t b σ)]

/-- Translation by a registry element. -/
def cellShift (ρ : r.Registry u) : Equiv.Perm (r.Cell u) :=
  Equiv.prodCongr (Equiv.addLeft ρ) (Equiv.refl _)

/-- Observed payload. -/
def observe (a : r.Cell u) : r.Pod u :=
  hearPod (advance a.1) a.2

theorem observe_cellShift (ρ : r.Registry u) (a : r.Cell u) :
    observe (cellShift ρ a) = hearPod (advance ρ) (observe a) := by
  change hearPod (advance (ρ + a.1)) a.2 = _
  rw [advance_add, map_mul]; rfl

/-- Lift a register, observed payload pair to a cell. -/
def packCell (ρ : r.Registry u) (ω : r.Pod u) : r.Cell u :=
  (ρ, (hearPod (advance ρ)).symm ω)

@[simp] theorem fst_packCell (ρ : r.Registry u) (ω : r.Pod u) :
    (packCell ρ ω).1 = ρ := rfl

@[simp] theorem observe_packCell (ρ : r.Registry u) (ω : r.Pod u) :
    observe (packCell ρ ω) = ω := Equiv.apply_symm_apply _ _

@[simp] theorem packCell_observe (a : r.Cell u) :
    packCell a.1 (observe a) = a :=
  Prod.ext rfl (Equiv.symm_apply_apply _ _)

theorem cell_ext {a b : r.Cell u} (hf : a.1 = b.1) (ho : observe a = observe b) :
    a = b :=
  calc
    _ = packCell a.1 (observe a) := (packCell_observe _).symm
    _ = packCell b.1 (observe b) := by rw [hf,ho]
    _ = _ := packCell_observe _

end Rack

open scoped Rack

variable (E : Env)

/-- Master grid. -/
abbrev GridM := HGrid (masterN E)

instance : NeZero (masterN E) := ⟨(masterN_pos E).ne'⟩
instance (i : Level) : NeZero (sideN E i) := ⟨by (suffices q0 : ∀ (capture : Rack) (capture_1 : Job E) (i : Fin capture.levels), ¬Rack.side capture capture_1 i = 0 from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                       (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _
                                                       (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
                                                       have q23 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q22 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i)).levels)
                                                       (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage)
                                                       (Rep.reidx q3 q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q10.run i)) q13 (Rep.reidx q5 q10) :);
                                                       have q15 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.2.levels) Level _ i _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (sideN._proof_1 E i) _ q15 :);
                                                       have q17 := (Transfer.tr_eq _ _ (sideN E i) _ _ _ q16 (@Transfer.tr_std q10.stage ℕ 0) :); have q20 := (fun (q18 : ShelfModel.Sample) => q0 (q2 (q10.run q18)) (q4 (q10.run q18))
                                                       (q11 q18) :); have q21 := (Transfer.finish _ _ (Transfer.tr_not _ _ q17) q20 :); (Transfer.doneBase q10.stage _ q21 :) :); (Transfer.discharge _ _ Level _ _ q9 q22 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q25 :)
                                                     exact Transfer.doneClose _ _ q27); clear i; intro capture capture i); exact NeZero.ne _⟩
def radix : ℕˢ := std E.ℓ
instance : NeZero (radix E) := ⟨by (suffices q0 : ¬Base.ℓ E.toBase = 0 from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q1 := @Transfer.tr_std ShelfModel.Stage.first ℕ (Base.ℓ E.toBase)
                                       have q2 := Transfer.tr_eq _ _ (radix E) _ _ _ q1 (@Transfer.tr_std ShelfModel.Stage.first ℕ 0)
                                       exact Transfer.finish _ _ (Transfer.tr_not _ _ q2) (fun (q3 : ShelfModel.Sample) => q0))); exact NeZero.ne _⟩

abbrev Marks := Marker ⟶ᵢ HZMod (masterN E)
abbrev Bits := Bit ⟶ᵢ HZMod (radix E)

abbrev Letter (i : Level) := HGrid (sideN E i)
def Letters : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Letters (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E))
def letter (x : Letters E) (r : Row) : Letter E (rowLevel r) := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Letters (delta% (delta% ρ.1).2) (delta% ρ.2)) × Fin
  (delta% (delta% (delta% ρ.1).1).2).levels × Bool × Fin (delta% (delta% (delta% ρ.1).1).2).copies) (fun ρ => Rack.Letter (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.2).1)) (fun ρ =>
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Letters (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2).levels × Bool × Fin
  (delta% (delta% (delta% ρ.1).1).2).copies) Row (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Letters (delta% (delta% ρ.1).2) (delta% ρ.2)) (Letters E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ =>
  Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) r) (Letter E (rowLevel r)) (by
                                                                    (set_option backward.isDefEq.respectTransparency false in
                                                                     let q14 := GermKit.U.standard Type
                                                                     let q21 := ProdObj (fixed Bool) Copy
                                                                     let q38 := Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
                                                                       (fixed Rack) Transfer.Prog.empty rack) (job E)
                                                                     have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q46 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) =>
                                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                       Rack.Letters ρ.1.2 ρ.2) _ _ q7 :); have q45 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Rack.Letters (q2 (q9.run i)) (q4 (q9.run i)))
                                                                       (q11 : Rep q9.stage x q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q9.run i)).levels)
                                                                       (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                       (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :);
                                                                       have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q2 (q9.run i)).levels) (@Transfer.Prog.models_empty q9.stage) q13 :);
                                                                       have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q9.stage)
                                                                       (@Transfer.tr_std q9.stage Type Bool) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q9.run i)).copies)
                                                                       (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                       (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ _ q2 q3 q9))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :);
                                                                       have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Copy _ (fun i => Fin (q2 (q9.run i)).copies) q16 q18 :); have q20 := (Transfer.Prog.rep_readType _
                                                                       (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i => Bool × Fin (q2 (q9.run i)).copies) q15 q20 :);
                                                                       have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q44 := (fun (q24 : Reidx q9.stage) (q25 : (i : ShelfModel.Sample) → Fin (q2 (q9.run
                                                                       (q24.run i))).levels × Bool × Fin (q2 (q9.run (q24.run i))).copies) (q26 : Rep q24.stage r q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                                       (fixed Rack) _ rack _ (fun i => q2 (q9.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q9) q24) :);
                                                                       have q28 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q9.run (q24.run i))) q27 (Rep.reidx (Rep.reidx q5 q9) q24) :);
                                                                       have q29 := (Transfer.Prog.models_push _ (fun ρ => Rack.Letters ρ.1.2 ρ.2) (Letters E) _ x _ (fun i => q10 (q24.run i)) q28 (@Rep.reidx _ _ _ x q10 q11 q24) :);
                                                                       have q30 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) Row _ r _ q25 q29 q26 :); have q31 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Type) q14 _ Level _ (fun i => Fin (q2 (q9.run (q24.run i))).levels) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q27))) :);
                                                                       have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q24.stage)
                                                                       (@Transfer.tr_std q24.stage Type Bool) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Copy _ (fun i => Fin (q2 (q9.run (q24.run i))).copies) q32
                                                                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage)
                                                                       (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q27))) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :);
                                                                       have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i => Bool × Fin (q2 (q9.run (q24.run i))).copies) q31 q34 :);
                                                                       have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj Level q21) _ r _ q25 q35 q26 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (@ifst._proof_1 Level q21 r) _ q36 :); have q39 := (@Transfer.Prog.models_push q24.stage ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Fin ρ.1.2.levels) Level q38
                                                                       (rowLevel r) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q24.run i))⟩, q4 (q9.run (q24.run i))⟩) (fun i => (q25 i).1) q28 q37 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (sideN._proof_1 E (rowLevel r)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (sideN E (rowLevel r)) _ (fun i => Rack.side (q2 (q9.run
                                                                       (q24.run i))) (q4 (q9.run (q24.run i))) (q25 i).1) (@Transfer.Prog.models_empty q24.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                       Grid ρ.2) _ _ q41 :); have q43 := (@Transfer.Prog.fits q24.stage
                                                                       ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Letters ρ.1.2 ρ.2) × Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) (fun ρ =>
                                                                       Rack.Letter ρ.1.1.1.2 ρ.1.1.2 ρ.2.1) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Letters ρ.1.2 ρ.2) (fun ρ =>
                                                                       Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) Row (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Letters ρ.1.2 ρ.2) (Letters E) q38 x) r)
                                                                       (Letter E (rowLevel r)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q24.run i))⟩, q4 (q9.run (q24.run i))⟩, q10 (q24.run i)⟩, q25 i⟩) q30 q42 :);
                                                                       (Transfer.doneBase q24.stage _ q43 :) :); (Transfer.discharge _ _ Row _ _ q23 q44 :) :); (Transfer.discharge _ _ (Letters E) _ _ q8 q45 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q48 :)
                                                                     exact Transfer.doneClose _ _ q50))

abbrev Dummy := HZMod (stepN E ^ 48)
instance : NeZero (stepN E) := ⟨by (suffices q0 : ∀ (capture : Rack) (capture_1 : Job E), ¬Rack.step capture capture_1 = 0 from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q13 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                         (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (stepN._proof_1 E) _ q7 :); have q9 := (Transfer.tr_eq _ _ (stepN E) _ _ _ q8 (@Transfer.tr_std q1 ℕ 0) :); have q11 := (fun
                                         (q10 : ShelfModel.Sample) => q0 (q2 q10) (q4 q10) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ (Transfer.tr_not _ _ q9) q11) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
                                         (Job E)) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q15 :)
                                       exact Transfer.doneClose _ _ q17); intro capture capture); exact NeZero.ne _⟩

/-- Packet. -/
def Packet : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E))

instance : HFinite (Letters E) := by (suffices q0 : ∀ (capture : Rack) (capture_1 : Job E), Finite (Rack.Letters capture capture_1) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                           (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Letters ρ.1.2 ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                           (Letters E) _ (fun i => Rack.Letters (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q9 :); have q12 := (fun
                                           (q11 : ShelfModel.Sample) => q0 (q2 q11) (q4 q11) :); have q13 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Letters E)) _ q10) q12 :); (Transfer.doneBase q1 _ q13 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q16 :)
                                         exact Transfer.doneClose _ _ q18); intro capture capture); infer_instance
instance : Nonempty (Letters E) := by (suffices q0 : ∀ (capture : Rack) (capture_1 : Job E), Nonempty (Rack.Letters capture capture_1) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                            (@Transfer.Prog.models_empty q1) q3 :); have q12 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                            (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Letters ρ.1.2 ρ.2) _ _ q7 :); have q10 := (fun (q9 : ShelfModel.Sample) => q0 (q2 q9) (q4 q9) :);
                                            have q11 := (Transfer.finish _ _ (Transfer.tr_nonempty (Letters E) _ q8) q10 :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q12 :) :);
                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q14 :)
                                          exact Transfer.doneClose _ _ q16); intro capture capture); infer_instance
instance : HFinite (Packet E) := by (suffices q0 : ∀ (capture : Rack) (capture_1 : Job E), Finite (Rack.Packet capture capture_1) from (by
                                        set_option backward.isDefEq.respectTransparency false in
                                        have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                          (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                          (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                          (Packet E) _ (fun i => Rack.Packet (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q9 :); have q12 := (fun
                                          (q11 : ShelfModel.Sample) => q0 (q2 q11) (q4 q11) :); have q13 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Packet E)) _ q10) q12 :); (Transfer.doneBase q1 _ q13 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q16 :)
                                        exact Transfer.doneClose _ _ q18); intro capture capture); infer_instance
instance : Nonempty (Packet E) := by (suffices q0 : ∀ (capture : Rack) (capture_1 : Job E), Nonempty (Rack.Packet capture capture_1) from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q12 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                           (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q7 :); have q10 := (fun (q9 : ShelfModel.Sample) => q0 (q2 q9) (q4 q9) :);
                                           have q11 := (Transfer.finish _ _ (Transfer.tr_nonempty (Packet E) _ q8) q10 :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q12 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q14 :)
                                         exact Transfer.doneClose _ _ q16); intro capture capture); infer_instance

def Pod : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Pod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E))

instance : HFinite (Pod E) := by (suffices q0 : ∀ (capture : Rack) (capture_1 : Job E), Finite (Rack.Pod capture capture_1) from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                       (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                       (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Pod E) _
                                       (fun i => Rack.Pod (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q9 :); have q12 := (fun (q11 : ShelfModel.Sample) => q0
                                       (q2 q11) (q4 q11) :); have q13 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Pod E)) _ q10) q12 :); (Transfer.doneBase q1 _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                       (@Transfer.tr_std q1 Type (Job E)) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q16 :)
                                     exact Transfer.doneClose _ _ q18); intro capture capture); infer_instance
instance : Nonempty (Pod E) := by (suffices q0 : ∀ (capture : Rack) (capture_1 : Job E), Nonempty (Rack.Pod capture capture_1) from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q16 := fun (q1 : ShelfModel.Stage) => have q14 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q12 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                        (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q7 :); have q10 := (fun (q9 : ShelfModel.Sample) => q0 (q2 q9) (q4 q9) :);
                                        have q11 := (Transfer.finish _ _ (Transfer.tr_nonempty (Pod E) _ q8) q10 :); (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q12 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q14 :)
                                      exact Transfer.doneClose _ _ q16); intro capture capture); infer_instance

abbrev Registry := Axis ⟶ᵢ GridM E
abbrev Cell := Registry E ×ᵢ Pod E

example : HFinite (Cell E) := inferInstance
example : HFinite (Marks E) := inferInstance
example : HFinite (Bits E) := inferInstance
example : HFinite (Dummy E) := inferInstance

variable {E}

def marks (x : Packet E) : Marks E := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Rack.Marks (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))
  (fun ρ => (delta% (delta% ρ.2).1)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (Packet E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed
  (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Marks E) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                             (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Rack.Packet (q2
                                             (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q9.run i))
                                             (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q9.run i)) q12
                                             (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) (Packet E) _ x _ q10 q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ Marker _ (fun i => Fin (q2 (q9.run i)).markers) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                             (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ markerCount._proof_1 _ q12))) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Job E)
                                             (fixed (Job E)) _ (job E) _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q16 :);
                                             have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q17 :);
                                             have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HZMod (masterN E)) _ (fun i => ZMod
                                             (Job.d (q4 (q9.run i)))) q15 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q9.stage
                                             ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet ρ.1.2 ρ.2) (fun ρ => Rack.Marks ρ.1.1.2 ρ.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ =>
                                             Rack.Packet ρ.1.2 ρ.2) (Packet E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
                                             (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Marks E) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩, q10 i⟩) q14 q21 :); (Transfer.doneBase q9.stage _ q22 :) :);
                                             (Transfer.discharge _ _ (Packet E) _ _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q24 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q26 :)
                                           exact Transfer.doneClose _ _ q28))
def bits (x : Packet E) : Bits E := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Rack.Bits (delta% (delta% (delta% ρ.1).1).2) E) (fun ρ =>
  (delta% (delta% (delta% ρ.2).2).1)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (Packet E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed
  (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Bits E) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         let q15 := GermKit.U.standard Type
                                         have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                           (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q7 :); have q29 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Rack.Packet (q2
                                           (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q9.run i))
                                           (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q9.run i)) q12 (Rep.reidx q5 q9) :);
                                           have q14 := (Transfer.Prog.models_push _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) (Packet E) _ x _ q10 q13 q11 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ BitSlot _ (fun i => Fin
                                           (Rack.slots (q2 (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                           (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ slotCount._proof_1 _ q12))) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ Mask _ (fun i => Fin (q2
                                           (q9.run i)).breadth) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage)
                                           (@Transfer.Prog.rep_read _ _ _ _ _ _ maskCount._proof_1 _ q12))) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ Batch _ (fun i => Fin (q2 (q9.run i)).batch)
                                           (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage)
                                           (@Transfer.Prog.rep_read _ _ _ _ _ _ batchCount._proof_1 _ q12))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (fixed Bool) _ (fun i => Bool) q18
                                           (@Transfer.tr_std q9.stage Type Bool) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (ProdObj Batch
                                           (fixed Bool)) _ (fun i => Fin (q2 (q9.run i)).batch × Bool) q17 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _
                                           (fun ρ => Type) q15 _ (ProdObj Mask (ProdObj Batch (fixed Bool))) _ (fun i => Fin (q2 (q9.run i)).breadth × Fin (q2 (q9.run i)).batch × Bool) q16 q22 :); have q24 := (Transfer.Prog.rep_readType _
                                           (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ Bit _ (fun i => Fin (Rack.slots (q2 (q9.run i))) × Fin (q2 (q9.run i)).breadth × Fin (q2
                                           (q9.run i)).batch × Bool) (@Transfer.Prog.models_empty q9.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (HZMod (radix E)) _ (fun i => ZMod (Base.ℓ E.toBase)) q25
                                           (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std _ ℕ _))) :);
                                           have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet ρ.1.2 ρ.2) (fun ρ =>
                                           Rack.Bits ρ.1.1.2 E) (fun ρ => ρ.2.2.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet ρ.1.2 ρ.2) (Packet E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ =>
                                           Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Bits E) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4
                                           (q9.run i)⟩, q10 i⟩) q14 q27 :); (Transfer.doneBase q9.stage _ q28 :) :); (Transfer.discharge _ _ (Packet E) _ _ q8 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
                                           (Job E)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q32 :)
                                         exact Transfer.doneClose _ _ q34))
def letters (x : Packet E) : Letters E := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Rack.Letters (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))
  (fun ρ => (delta% (delta% (delta% (delta% ρ.2).2).2).1)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (Packet E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack)
  (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Letters E) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                 (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q18 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _
                                                 (fun ρ => Job E) (fixed (Job E)) _ (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q7 :); have q17 := (fun (q9 : Reidx q1)
                                                 (q10 : (i : ShelfModel.Sample) → Rack.Packet (q2 (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _
                                                 (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4
                                                 (q9.run i)) q12 (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) (Packet E) _ x _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _
                                                 (fun ρ => Rack.Letters ρ.1.2 ρ.2) _ _ q13 :); have q16 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet ρ.1.2 ρ.2) (fun ρ =>
                                                 Rack.Letters ρ.1.1.2 ρ.1.2) (fun ρ => ρ.2.2.2.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet ρ.1.2 ρ.2) (Packet E) (Transfer.Prog.push
                                                 ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Letters E) (fun i =>
                                                 ⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩, q10 i⟩) q14 q15 :); (Transfer.doneBase q9.stage _ q16 :) :); (Transfer.discharge _ _ (Packet E) _ _ q8 q17 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q20 :)
                                               exact Transfer.doneClose _ _ q22))
def dummy (x : Packet E) : Dummy E := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Rack.Dummy (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))
  (fun ρ => (delta% (delta% (delta% (delta% (delta% ρ.2).2).2).2).1)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (Packet E) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Dummy E) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q15 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 48 (stepN E)
                                           have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                             (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Rack.Packet (q2
                                             (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q9.run i))
                                             (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q9.run i)) q12
                                             (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) (Packet E) _ x _ q10 q13 q11 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (stepN._proof_1 E) _ q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepN E) _ (fun i => Rack.step (q2 (q9.run i)) (q4 (q9.run i)))
                                             (@Transfer.Prog.models_empty q9.stage) q16 :); have q18 := (@Transfer.Prog.models_empty q9.stage :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q17 :);
                                             have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (stepN E ^ 48 :) _ (fun i => Rack.step (q2 (q9.run i)) (q4 (q9.run i)) ^ 48 :) q18 q19 :);
                                             have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q9.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet ρ.1.2 ρ.2) (fun ρ =>
                                             Rack.Dummy ρ.1.1.2 ρ.1.2) (fun ρ => ρ.2.2.2.2.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet ρ.1.2 ρ.2) (Packet E) (Transfer.Prog.push
                                             ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Dummy E) (fun i => ⟨⟨⟨PUnit.unit, q2
                                             (q9.run i)⟩, q4 (q9.run i)⟩, q10 i⟩) q14 q21 :); (Transfer.doneBase q9.stage _ q22 :) :); (Transfer.discharge _ _ (Packet E) _ _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                             (@Transfer.tr_std q1 Type (Job E)) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q26 :)
                                           exact Transfer.doneClose _ _ q28))
def spare (x : Packet E) : Marks E := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Rack.Marks (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))
  (fun ρ => (delta% (delta% (delta% (delta% (delta% (delta% ρ.2).2).2).2).2).1)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (Packet E) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Marks E) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q24 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _
                                             (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q7 :); have q23 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Rack.Packet (q2
                                             (q9.run i)) (q4 (q9.run i))) (q11 : Rep q9.stage x q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q9.run i))
                                             (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q9.run i)) q12
                                             (Rep.reidx q5 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) (Packet E) _ x _ q10 q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ Marker _ (fun i => Fin (q2 (q9.run i)).markers) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                             (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ markerCount._proof_1 _ q12))) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Job E)
                                             (fixed (Job E)) _ (job E) _ (fun i => q4 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q16 :);
                                             have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q4 (q9.run i))) (@Transfer.Prog.models_empty q9.stage) q17 :);
                                             have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ZMod ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HZMod (masterN E)) _ (fun i => ZMod
                                             (Job.d (q4 (q9.run i)))) q15 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q9.stage
                                             ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × Rack.Packet ρ.1.2 ρ.2) (fun ρ => Rack.Marks ρ.1.1.2 ρ.1.2) (fun ρ => ρ.2.2.2.2.2.1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E)
                                             (fun ρ => Rack.Packet ρ.1.2 ρ.2) (Packet E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
                                             (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (Marks E) (fun i => ⟨⟨⟨PUnit.unit, q2 (q9.run i)⟩, q4 (q9.run i)⟩, q10 i⟩) q14 q21 :); (Transfer.doneBase q9.stage _ q22 :) :);
                                             (Transfer.discharge _ _ (Packet E) _ _ q8 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q24 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q26 :)
                                           exact Transfer.doneClose _ _ q28))

def chop (i : Level) (z : GridM E) : Letter E i :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Job E) × Rack) × Fin (delta% ρ.2).levels) × Grid (Job.d (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Rack.Letter (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => DFunLike.coe (Rack.chop (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (delta% ρ.2))
    (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Job E) × Rack) × Fin (delta% ρ.2).levels) (fun ρ => Grid (Job.d (delta% (delta% (delta% ρ.1).1).2))) (GridM E) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Job E) × Rack) (fun ρ => Fin
    (delta% ρ.2).levels) Level (Transfer.Prog.push ((_ : PUnit.{1}) × Job E) (fun ρ => Rack) (fixed Rack) (Transfer.Prog.push PUnit.{1} (fun ρ => Job E) (fixed (Job E)) Transfer.Prog.empty (job E)) rack) i) z) (Letter E i) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q23 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Job E) × Rack) (fun ρ => Fin ρ.2.levels) Level (Transfer.Prog.push ((_ : PUnit.{1}) × Job E) (fun ρ => Rack) (fixed Rack) (Transfer.Prog.push PUnit.{1} (fun ρ => Job E) (fixed
         (Job E)) Transfer.Prog.empty (job E)) rack) i
       have q35 := fun (q1 : ShelfModel.Stage) => have q33 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels)
         (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q31 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q30 := (fun (q10 : Reidx q1)
         (q11 : (i : ShelfModel.Sample) → Fin (q2 (q10.run i)).levels) (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q10.run i))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q5 q10) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i =>
         Job.d (q4 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q15 :); have q29 := (fun (q17 : Reidx q10.stage) (q18 : (i : ShelfModel.Sample) → Grid (Job.d
         (q4 (q10.run (q17.run i))))) (q19 : Rep q17.stage z q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q10.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage)
         (Rep.reidx (Rep.reidx q5 q10) q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q10.run (q17.run i))) q20 (Rep.reidx (Rep.reidx q3 q10) q17) :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2.levels) Level _ i _ (fun i => q11 (q17.run i)) q21 (Rep.reidx q12 q17) :); have q24 := (@Transfer.Prog.models_push q17.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Job E) × Rack) × Fin ρ.2.levels) (fun ρ => Grid (Job.d ρ.1.1.2)) (GridM E) q23 z (fun i => ⟨⟨⟨PUnit.unit, q4 (q10.run (q17.run i))⟩, q2 (q10.run (q17.run i))⟩, q11 (q17.run i)⟩) q18 q22 q19 :);
         have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (sideN._proof_1 E i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
         (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q10) q17)) (Rep.reidx (Rep.reidx q5 q10) q17)) (Rep.reidx q12 q17)) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (sideN E i) _ (fun i =>
         Rack.side (q2 (q10.run (q17.run i))) (q4 (q10.run (q17.run i))) (q11 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q26 :);
         have q28 := (@Transfer.Prog.fits q17.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Job E) × Rack) × Fin ρ.2.levels) × Grid (Job.d ρ.1.1.2)) (fun ρ => Rack.Letter ρ.1.1.2 ρ.1.1.1.2 ρ.1.2) (fun ρ => DFunLike.coe
         (Rack.chop ρ.1.1.2 ρ.1.1.1.2 ρ.1.2) ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Job E) × Rack) × Fin ρ.2.levels) (fun ρ => Grid (Job.d ρ.1.1.2)) (GridM E) q23 z) (Letter E i) (fun i => ⟨⟨⟨⟨PUnit.unit, q4 (q10.run
         (q17.run i))⟩, q2 (q10.run (q17.run i))⟩, q11 (q17.run i)⟩, q18 i⟩) q24 q27 :); (Transfer.doneBase q17.stage _ q28 :) :); (Transfer.discharge _ _ (GridM E) _ _ q16 q29 :) :); (Transfer.discharge _ _ Level _ _ q9 q30 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q33 :)
       exact Transfer.doneClose _ _ q35))

def advance (ρ : Registry E) : HPerm (Packet E) := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col (delta% (delta% ρ.1).2) → Grid
  (Job.d (delta% ρ.2)))) (fun ρ => Equiv.Perm (Rack.Packet (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (fun ρ => Rack.advance (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin
  (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col (delta% (delta% ρ.1).2) → Grid (Job.d (delta% ρ.2))) (Registry E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) ρ) (HPerm (Packet E)) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        let q10 := GermKit.U.standard Type
                                                        have q43 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                          (@Transfer.tr_std q1 Type Bool) :); have q41 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                          (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
                                                          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _
                                                          (fun ρ => Type) q10 _ Copy _ (fun i => Fin (q2 i).copies) q12 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                          (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q6))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :);
                                                          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 i).copies) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _
                                                          (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin (q2 i).levels × Bool × Fin (q2 i).copies)
                                                          (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Col _ (fun i => Rack.Col (q2 i)) q17
                                                          (@Transfer.Prog.rep_readType q1 _ _ _ _ q6) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Type) q10 _ Axis _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) q19 :); have q39 := (fun
                                                          (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ q4
                                                          (@Transfer.Prog.models_empty q1) q5 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                          (masterN E) _ (fun i => Job.d (q4 i)) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q23 :);
                                                          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (GridM E) _ (fun i => Grid (Job.d (q4 i))) q20 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          ρ.1.2 → ρ.2) _ _ q25 :); have q38 := (fun (q27 : Reidx q1) (q28 : (i : ShelfModel.Sample) → (Fin (q2 (q27.run i)).levels × Bool × Fin (q2 (q27.run i)).copies) × Rack.Col (q2
                                                          (q27.run i)) → Grid (Job.d (q4 (q27.run i)))) (q29 : Rep q27.stage ρ q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q27.run i))
                                                          (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q3 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q27.run i)) q30
                                                          (Rep.reidx q5 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))
                                                          (Registry E) _ ρ _ q28 q31 q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Packet E) _ (fun i => Rack.Packet (q2 (q27.run i)) (q4 (q27.run i)))
                                                          (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q31 :);
                                                          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Packet E) _ (fun i => Rack.Packet (q2 (q27.run i)) (q4 (q27.run i))) q33 q34 :);
                                                          have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q35 :); have q37 := (@Transfer.Prog.fits q27.stage
                                                          ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) (fun ρ => Equiv.Perm (Rack.Packet ρ.1.1.2 ρ.1.2))
                                                          (fun ρ => Rack.advance ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))
                                                          (Registry E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack)
                                                          (job E)) ρ) (HPerm (Packet E)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q27.run i)⟩, q4 (q27.run i)⟩, q28 i⟩) q32 q36 :); (Transfer.doneBase q27.stage _ q37 :) :); (Transfer.discharge _ _
                                                          (Registry E) _ _ q26 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q39 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q41 :)
                                                        exact Transfer.doneClose _ _ q43))

def cellShift (ρ : Registry E) : HPerm (Cell E) := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col (delta% (delta% ρ.1).2) → Grid
  (Job.d (delta% ρ.2)))) (fun ρ => Equiv.Perm (Rack.Cell (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (fun ρ => Rack.cellShift (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin
  (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col (delta% (delta% ρ.1).2) → Grid (Job.d (delta% ρ.2))) (Registry E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) ρ) (HPerm (Cell E)) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        let q10 := GermKit.U.standard Type
                                                        have q59 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                          (@Transfer.tr_std q1 Type Bool) :); have q57 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                          (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
                                                          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _
                                                          (fun ρ => Type) q10 _ Copy _ (fun i => Fin (q2 i).copies) q12 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                          (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q6))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :);
                                                          have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 i).copies) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _
                                                          (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin (q2 i).levels × Bool × Fin (q2 i).copies)
                                                          (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Col _ (fun i => Rack.Col (q2 i)) q17
                                                          (@Transfer.Prog.rep_readType q1 _ _ _ _ q6) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Type) q10 _ Axis _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) q19 :); have q55 := (fun
                                                          (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ q4
                                                          (@Transfer.Prog.models_empty q1) q5 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                          (masterN E) _ (fun i => Job.d (q4 i)) (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q23 :);
                                                          have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (GridM E) _ (fun i => Grid (Job.d (q4 i))) q20 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          ρ.1.2 → ρ.2) _ _ q25 :); have q54 := (fun (q27 : Reidx q1) (q28 : (i : ShelfModel.Sample) → (Fin (q2 (q27.run i)).levels × Bool × Fin (q2 (q27.run i)).copies) × Rack.Col (q2
                                                          (q27.run i)) → Grid (Job.d (q4 (q27.run i)))) (q29 : Rep q27.stage ρ q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q27.run i))
                                                          (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q3 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q27.run i)) q30
                                                          (Rep.reidx q5 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))
                                                          (Registry E) _ ρ _ q28 q31 q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Level _ (fun i => Fin (q2 (q27.run i)).levels)
                                                          (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage)
                                                          (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q30))) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed Bool) _ (fun i => Bool)
                                                          (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type Bool) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Copy _ (fun i => Fin (q2
                                                          (q27.run i)).copies) q34 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage)
                                                          (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q30))) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :);
                                                          have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 (q27.run i)).copies) q33 q36 :);
                                                          have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin (q2
                                                          (q27.run i)).levels × Bool × Fin (q2 (q27.run i)).copies) (@Transfer.Prog.models_empty q27.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Col _
                                                          (fun i => Rack.Col (q2 (q27.run i))) q39 (@Transfer.Prog.rep_readType _ _ _ _ _ q30) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :);
                                                          have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Axis _ (fun i => (Fin (q2 (q27.run i)).levels × Bool × Fin (q2 (q27.run i)).copies) × Rack.Col (q2 (q27.run i)))
                                                          (@Transfer.Prog.models_empty q27.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q4 (q27.run i)))
                                                          (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                          (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q5 q27))) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _
                                                          (fun ρ => Type) q10 _ (GridM E) _ (fun i => Grid (Job.d (q4 (q27.run i)))) q42 q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q45 :);
                                                          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Registry E) _ (fun i => (Fin (q2 (q27.run i)).levels × Bool × Fin (q2 (q27.run i)).copies) × Rack.Col (q2
                                                          (q27.run i)) → Grid (Job.d (q4 (q27.run i)))) (@Transfer.Prog.models_empty q27.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Pod E) _ (fun i =>
                                                          Rack.Pod (q2 (q27.run i)) (q4 (q27.run i))) q47 (@Transfer.Prog.rep_readType _ _ _ _ _ q31) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :);
                                                          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Cell E) _ (fun i => ((Fin (q2 (q27.run i)).levels × Bool × Fin (q2 (q27.run i)).copies) × Rack.Col (q2
                                                          (q27.run i)) → Grid (Job.d (q4 (q27.run i)))) × Rack.Pod (q2 (q27.run i)) (q4 (q27.run i))) (@Transfer.Prog.models_empty q27.stage) q49 :); have q51 := (Transfer.Prog.models_push _
                                                          (fun ρ => Type) q10 _ (Cell E) _ (fun i => ((Fin (q2 (q27.run i)).levels × Bool × Fin (q2 (q27.run i)).copies) × Rack.Col (q2 (q27.run i)) → Grid (Job.d (q4 (q27.run i)))) × Rack.Pod
                                                          (q2 (q27.run i)) (q4 (q27.run i))) q50 q49 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q51 :); have q53 := (@Transfer.Prog.fits q27.stage
                                                          ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) (fun ρ => Equiv.Perm (Rack.Cell ρ.1.1.2 ρ.1.2))
                                                          (fun ρ => Rack.cellShift ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))
                                                          (Registry E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack)
                                                          (job E)) ρ) (HPerm (Cell E)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q27.run i)⟩, q4 (q27.run i)⟩, q28 i⟩) q32 q52 :); (Transfer.doneBase q27.stage _ q53 :) :); (Transfer.discharge _ _
                                                          (Registry E) _ _ q26 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q55 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q57 :)
                                                        exact Transfer.doneClose _ _ q59))

def hearPod (p : HPerm (Packet E)) : HPerm (Pod E) := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × (Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2) ≃ Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ =>
  Equiv.Perm (Rack.Pod (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (fun ρ => DFunLike.coe Rack.hearPod (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet (delta% (delta% ρ.1).2)
  (delta% ρ.2) ≃ Rack.Packet (delta% (delta% ρ.1).2) (delta% ρ.2)) (HPerm (Packet E)) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
  (fixed Rack) Transfer.Prog.empty rack) (job E)) p) (HPerm (Pod E)) (by
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                             (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q25 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) =>
                                                             have q7 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ q4 q6 q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             Rack.Packet ρ.1.2 ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet E) _ (fun i => Rack.Packet (q2 i) (q4 i))
                                                             (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet E) _ (fun i => Rack.Packet (q2 i)
                                                             (q4 i)) q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q10 :); have q23 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → Rack.Packet (q2
                                                             (q12.run i)) (q4 (q12.run i)) ≃ Rack.Packet (q2 (q12.run i)) (q4 (q12.run i))) (q14 : Rep q12.stage p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                             (fixed Rack) _ rack _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed
                                                             (Job E)) _ (job E) _ (fun i => q4 (q12.run i)) q15 (Rep.reidx q5 q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2) (HPerm
                                                             (Packet E)) _ p _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Pod E) _ (fun i => Rack.Pod (q2 (q12.run i)) (q4
                                                             (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             Rack.Pod ρ.1.2 ρ.2) _ _ q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Pod E) _ (fun i => Rack.Pod (q2 (q12.run i)) (q4
                                                             (q12.run i))) q18 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q12.stage
                                                             ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × (Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2)) (fun ρ => Equiv.Perm (Rack.Pod ρ.1.1.2 ρ.1.2)) (fun ρ =>
                                                             DFunLike.coe Rack.hearPod ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2) (HPerm (Packet E))
                                                             (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) p)
                                                             (HPerm (Pod E)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q4 (q12.run i)⟩, q13 i⟩) q17 q21 :); (Transfer.doneBase q12.stage _ q22 :) :); (Transfer.discharge _ _ (HPerm
                                                             (Packet E)) _ _ q11 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q25 :) :);
                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q27 :)
                                                           exact Transfer.doneClose _ _ q29))

def observe (a : Cell E) : Pod E := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col (delta% (delta% ρ.1).2) → Grid (Job.d
  (delta% ρ.2))) × Rack.Pod (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Rack.Pod (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Rack.observe (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E)
  (fun ρ => ((Fin (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col (delta% (delta% ρ.1).2) → Grid (Job.d (delta% ρ.2))) × Rack.Pod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Cell E) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) a) (Pod E) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         let q10 := GermKit.U.standard Type
                                         have q45 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                           (@Transfer.tr_std q1 Type Bool) :); have q43 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _
                                           (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q10 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q9 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Copy _ (fun i => Fin (q2 i).copies) q12
                                           (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q6))) :);
                                           have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin
                                           (q2 i).copies) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin
                                           (q2 i).levels × Bool × Fin (q2 i).copies) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Col _ (fun i => Rack.Col (q2 i)) q17
                                           (@Transfer.Prog.rep_readType q1 _ _ _ _ q6) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Axis _
                                           (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) q19 :); have q41 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) =>
                                           have q21 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (masterN._proof_1 E) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q4 i)) (@Transfer.Prog.models_empty q1) q22 :);
                                           have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (GridM E) _ (fun i => Grid (Job.d (q4 i))) q20 q24 :);
                                           have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Registry E) _ (fun i => (Fin (q2 i).levels × Bool × Fin
                                           (q2 i).copies) × Rack.Col (q2 i) → Grid (Job.d (q4 i))) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ q4 q6 q5 :);
                                           have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Pod E) _ (fun i => Rack.Pod (q2 i)
                                           (q4 i)) q27 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q40 := (fun (q32 : Reidx q1) (q33 : (i : ShelfModel.Sample) → ((Fin (q2
                                           (q32.run i)).levels × Bool × Fin (q2 (q32.run i)).copies) × Rack.Col (q2 (q32.run i)) → Grid (Job.d (q4 (q32.run i)))) × Rack.Pod (q2 (q32.run i)) (q4 (q32.run i))) (q34 : Rep q32.stage a q33) =>
                                           have q35 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q3 q32) :);
                                           have q36 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q32.run i)) q35 (Rep.reidx q5 q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                           ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (Cell E) _ a _ q33 q36 q34 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           Rack.Pod ρ.1.2 ρ.2) _ _ q36 :); have q39 := (@Transfer.Prog.fits q32.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid
                                           (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) (fun ρ => Rack.observe ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ =>
                                           ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (Cell E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E))
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) a) (Pod E) (fun i => ⟨⟨⟨PUnit.unit, q2 (q32.run i)⟩, q4 (q32.run i)⟩, q33 i⟩) q37 q38 :);
                                           (Transfer.doneBase q32.stage _ q39 :) :); (Transfer.discharge _ _ (Cell E) _ _ q31 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q41 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q43 :)
                                         exact Transfer.doneClose _ _ q45))

def packCell (ρ : Registry E) (ω : Pod E) : Cell E :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col (delta% (delta% ρ.1).2) → Grid (Job.d (delta% ρ.2)))) × Rack.Pod
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Rack.Cell (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Rack.packCell (delta% (delta% ρ.1).2) (delta% ρ.2))
    (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col (delta% (delta% ρ.1).2) → Grid (Job.d (delta% ρ.2)))) (fun ρ => Rack.Pod
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Pod E) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col
    (delta% (delta% ρ.1).2) → Grid (Job.d (delta% ρ.2))) (Registry E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack)
    (job E)) ρ) ω) (Cell E) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q10 := GermKit.U.standard Type
       have q64 := fun (q1 : ShelfModel.Stage) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q62 := (fun
         (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q7 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q7 :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q9 :);
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Copy _ (fun i => Fin (q2 i).copies) q12 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
         (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q6))) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (ProdObj
         (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 i).copies) q11 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin
         (q2 i).levels × Bool × Fin (q2 i).copies) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Col _ (fun i => Rack.Col (q2 i)) q17 (@Transfer.Prog.rep_readType q1 _ _ _ _ q6) :);
         have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Axis _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i))
         (@Transfer.Prog.models_empty q1) q19 :); have q60 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 (job E) q4) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q4 i))
         (@Transfer.Prog.models_empty q1) q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (GridM E) _ (fun i => Grid (Job.d
         (q4 i))) q20 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q59 := (fun (q27 : Reidx q1) (q28 : (i : ShelfModel.Sample) → (Fin (q2 (q27.run i)).levels × Bool × Fin (q2
         (q27.run i)).copies) × Rack.Col (q2 (q27.run i)) → Grid (Job.d (q4 (q27.run i)))) (q29 : Rep q27.stage ρ q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q27.run i))
         (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q3 q27) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q27.run i)) q30 (Rep.reidx q5 q27) :);
         have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q31 :); have q58 := (fun (q33 : Reidx q27.stage) (q34 : (i : ShelfModel.Sample) → Rack.Pod (q2 (q27.run (q33.run i))) (q4 (q27.run (q33.run i))))
         (q35 : Rep q33.stage ω q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q27.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q3 q27) q33) :);
         have q37 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ (job E) _ (fun i => q4 (q27.run (q33.run i))) q36 (Rep.reidx (Rep.reidx q5 q27) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
         (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) (Registry E) _ ρ _ (fun i => q28 (q33.run i)) q37 (Rep.reidx q29 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2)
         (Pod E) _ ω _ q34 q38 q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Level _ (fun i => Fin (q2 (q27.run (q33.run i))).levels) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q36))) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _
         (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage Type Bool) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Copy _ (fun i => Fin (q2 (q27.run
         (q33.run i))).copies) q41 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q36))) :);
         have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 (q27.run
         (q33.run i))).copies) q40 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin (q2 (q27.run
         (q33.run i))).levels × Bool × Fin (q2 (q27.run (q33.run i))).copies) (@Transfer.Prog.models_empty q33.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Col _ (fun i => Rack.Col (q2 (q27.run
         (q33.run i)))) q46 (@Transfer.Prog.rep_readType _ _ _ _ _ q36) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Axis _ (fun i => (Fin
         (q2 (q27.run (q33.run i))).levels × Bool × Fin (q2 (q27.run (q33.run i))).copies) × Rack.Col (q2 (q27.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q4 (q27.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
         (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q5 q27) q33))) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (GridM E) _
         (fun i => Grid (Job.d (q4 (q27.run (q33.run i))))) q49 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Registry E) _ (fun i =>
         (Fin (q2 (q27.run (q33.run i))).levels × Bool × Fin (q2 (q27.run (q33.run i))).copies) × Rack.Col (q2 (q27.run (q33.run i))) → Grid (Job.d (q4 (q27.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q53 :);
         have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Pod E) _ (fun i => Rack.Pod (q2 (q27.run (q33.run i))) (q4 (q27.run (q33.run i)))) q54 (@Transfer.Prog.rep_readType _ _ _ _ _ q37) :);
         have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q55 :); have q57 := (@Transfer.Prog.fits q33.stage
         ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) × Rack.Pod ρ.1.1.2 ρ.1.2) (fun ρ => Rack.Cell ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
         Rack.packCell ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) (Pod E)
         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) (Registry E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E)
         (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) ρ) ω) (Cell E) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q27.run (q33.run i))⟩, q4 (q27.run (q33.run i))⟩, q28
         (q33.run i)⟩, q34 i⟩) q39 q56 :); (Transfer.doneBase q33.stage _ q57 :) :); (Transfer.discharge _ _ (Pod E) _ _ q32 q58 :) :); (Transfer.discharge _ _ (Registry E) _ _ q26 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type (Job E)) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q62 :)
       exact Transfer.doneClose _ _ q64))

set_option maxHeartbeats 4000000 in
theorem observe_cellShift (ρ : Registry E) (a : Cell E) :
    observe (cellShift ρ a) = hearPod (advance ρ) (observe a) := by
  (suffices q0 : ∀ (capture : Rack), ∀ (x5 : Job E), ∀ (x6 : (Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid (Job.d x5)), ∀ (x7 : ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid
     (Job.d x5)) × Rack.Pod capture x5), @Eq (Rack.Pod capture x5) (@Rack.observe E capture x5 (@DFunLike.coe (((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid
     (Job.d x5)) × Rack.Pod capture x5 ≃ ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid (Job.d x5)) × Rack.Pod capture x5) (((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid
     (Job.d x5)) × Rack.Pod capture x5) (fun x => ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid (Job.d x5)) × Rack.Pod capture x5) _ (Rack.cellShift x6) x7)) (@DFunLike.coe
     (Rack.Pod capture x5 ≃ Rack.Pod capture x5) (Rack.Pod capture x5) (fun x => Rack.Pod capture x5) _ (DFunLike.coe Rack.hearPod (Rack.advance x6)) (Rack.observe x7)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := job E
      let q11 := GermKit.U.standard Type
      let q13 := fixed Bool
      let q17 := ProdObj q13 Copy
      let q26 := masterN E
      let q29 := GridM E
      let q35 := Registry E
      let q58 := Pod E
      let q64 := Cell E
      let q98 := HEquiv.eval (cellShift ρ) a
      have q109 := fun (q65 : ShelfModel.Stage) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q65) (@Transfer.tr_std q65 Type Bool) :); have q107 := (fun
        (q66 : ShelfModel.Sample → Rack) (q67 : Rep q65 rack q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q66 (@Transfer.Prog.models_empty q65) q67 :);
        have q71 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q66 i).levels) (@Transfer.Prog.models_empty q65) q71 :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Level _ (fun i => Fin (q66 i).levels) (@Transfer.Prog.models_empty q65) q73 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Copy _ (fun i => Fin (q66 i).copies) q75 (@Transfer.Prog.rep_readType q65 _ _ _ _ (@Transfer.Prog.models_push q65 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q65) (@Transfer.Prog.rep_read q65 _ _ _ _ _ copyCount._proof_1 _ q70))) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q11 _ q17 _ (fun i => Bool × Fin (q66 i).copies) q74 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Row _ (fun i => Fin
        (q66 i).levels × Bool × Fin (q66 i).copies) (@Transfer.Prog.models_empty q65) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Col _ (fun i => Rack.Col (q66 i)) q80
        (@Transfer.Prog.rep_readType q65 _ _ _ _ q70) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Axis _ (fun i => (Fin
        (q66 i).levels × Bool × Fin (q66 i).copies) × Rack.Col (q66 i)) (@Transfer.Prog.models_empty q65) q82 :); have q105 := (fun (q68 : ShelfModel.Sample → Job E) (q69 : Rep q65 q6 q68) => have q84 := (Transfer.Prog.models_push _
        (fun ρ => Job E) (fixed (Job E)) _ q6 _ q68 (@Transfer.Prog.models_empty q65) q69 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q26 _ (fun i => Job.d (q68 i)) (@Transfer.Prog.models_empty q65) q85 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _
        (fun i => Grid (Job.d (q68 i))) q83 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q35 _ (fun i => (Fin (q66 i).levels × Bool × Fin
        (q66 i).copies) × Rack.Col (q66 i) → Grid (Job.d (q68 i))) (@Transfer.Prog.models_empty q65) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ q68 q70 q69 :);
        have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q58 _ (fun i => Rack.Pod (q66 i) (q68 i)) q90 q92 :);
        have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q93 :); have q104 := (fun (q95 : Reidx q65) (q96 : (i : ShelfModel.Sample) → ((Fin (q66 (q95.run i)).levels × Bool × Fin (q66 (q95.run i)).copies) × Rack.Col (q66
        (q95.run i)) → Grid (Job.d (q68 (q95.run i)))) × Rack.Pod (q66 (q95.run i)) (q68 (q95.run i))) (q97 : Rep q95.stage q98 q96) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q66
        (q95.run i)) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx q67 q95) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ (fun i => q68 (q95.run i)) q99 (Rep.reidx q69 q95) :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) q64 _ q98 _ q96 q100 q97 :); have q102 := (Transfer.Prog.rep_readType _
        (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q100 :); have q103 := (@Transfer.Prog.fits q95.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid
        (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) (fun ρ => Rack.observe ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ =>
        ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
        (fixed Rack) Transfer.Prog.empty rack) q6) q98) q58 (fun i => ⟨⟨⟨PUnit.unit, q66 (q95.run i)⟩, q68 (q95.run i)⟩, q96 i⟩) q101 q102 :); (Transfer.doneBase q95.stage _ q103 :) :); (Transfer.discharge _ _ q64 _ _ q94 q104 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type (Job E)) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type Rack) q107 :)
      have q193 := fun (q136 : ShelfModel.Stage) => have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q136) (@Transfer.tr_std q136 Type Bool) :); have q191 := (fun
        (q137 : ShelfModel.Sample → Rack) (q138 : Rep q136 rack q137) => have q141 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q137 (@Transfer.Prog.models_empty q136) q138 :);
        have q142 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q137 i).levels) (@Transfer.Prog.models_empty q136) q142 :);
        have q144 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Level _ (fun i => Fin (q137 i).levels) (@Transfer.Prog.models_empty q136) q144 :);
        have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Copy _ (fun i => Fin (q137 i).copies) q146 (@Transfer.Prog.rep_readType q136 _ _ _ _ (@Transfer.Prog.models_push q136 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q136) (@Transfer.Prog.rep_read q136 _ _ _ _ _ copyCount._proof_1 _ q141))) :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q147 :); have q149 := (Transfer.Prog.models_push _
        (fun ρ => Type) q11 _ q17 _ (fun i => Bool × Fin (q137 i).copies) q145 q148 :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Row _
        (fun i => Fin (q137 i).levels × Bool × Fin (q137 i).copies) (@Transfer.Prog.models_empty q136) q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Col _ (fun i => Rack.Col (q137 i)) q151
        (@Transfer.Prog.rep_readType q136 _ _ _ _ q141) :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Axis _ (fun i => (Fin
        (q137 i).levels × Bool × Fin (q137 i).copies) × Rack.Col (q137 i)) (@Transfer.Prog.models_empty q136) q153 :); have q189 := (fun (q139 : ShelfModel.Sample → Job E) (q140 : Rep q136 q6 q139) =>
        have q155 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ q139 (@Transfer.Prog.models_empty q136) q140 :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q155 :);
        have q157 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Job.d (q139 i)) (@Transfer.Prog.models_empty q136) q156 :); have q158 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q157 :);
        have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i => Grid (Job.d (q139 i))) q154 q158 :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q159 :); have q188 := (fun
        (q161 : Reidx q136) (q162 : (i : ShelfModel.Sample) → (Fin (q137 (q161.run i)).levels × Bool × Fin (q137 (q161.run i)).copies) × Rack.Col (q137 (q161.run i)) → Grid (Job.d (q139 (q161.run i)))) (q163 : Rep q161.stage ρ q162) =>
        have q164 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q137 (q161.run i)) (@Transfer.Prog.models_empty q161.stage) (Rep.reidx q138 q161) :); have q165 := (Transfer.Prog.models_push _ (fun ρ =>
        Job E) (fixed (Job E)) _ q6 _ (fun i => q139 (q161.run i)) q164 (Rep.reidx q140 q161) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid
        (Job.d ρ.2)) q35 _ ρ _ q162 q165 q163 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Level _ (fun i => Fin (q137 (q161.run i)).levels) (@Transfer.Prog.models_empty q161.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q161.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q164))) :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q161.stage) (@Transfer.tr_std q161.stage Type Bool) :); have q169 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q11 _ Copy _ (fun i => Fin (q137 (q161.run i)).copies) q168 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q161.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q164))) :); have q170 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q17 _ (fun i =>
        Bool × Fin (q137 (q161.run i)).copies) q167 q170 :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Row _ (fun i => Fin (q137
        (q161.run i)).levels × Bool × Fin (q137 (q161.run i)).copies) (@Transfer.Prog.models_empty q161.stage) q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Col _ (fun i => Rack.Col (q137 (q161.run i))) q173
        (@Transfer.Prog.rep_readType _ _ _ _ _ q164) :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Axis _ (fun i => (Fin (q137
        (q161.run i)).levels × Bool × Fin (q137 (q161.run i)).copies) × Rack.Col (q137 (q161.run i))) (@Transfer.Prog.models_empty q161.stage) q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Job.d
        (q139 (q161.run i))) (@Transfer.Prog.models_empty q161.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q161.stage)
        (Rep.reidx q140 q161))) :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i => Grid (Job.d (q139 (q161.run i)))) q176 q178 :);
        have q180 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q35 _ (fun i => (Fin (q137 (q161.run i)).levels × Bool × Fin (q137
        (q161.run i)).copies) × Rack.Col (q137 (q161.run i)) → Grid (Job.d (q139 (q161.run i)))) (@Transfer.Prog.models_empty q161.stage) q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q58 _ (fun i => Rack.Pod
        (q137 (q161.run i)) (q139 (q161.run i))) q181 (@Transfer.Prog.rep_readType _ _ _ _ _ q165) :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q11 _ q64 _ (fun i => ((Fin (q137 (q161.run i)).levels × Bool × Fin (q137 (q161.run i)).copies) × Rack.Col (q137 (q161.run i)) → Grid (Job.d (q139 (q161.run i)))) × Rack.Pod (q137 (q161.run i)) (q139 (q161.run i)))
        (@Transfer.Prog.models_empty q161.stage) q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q64 _ (fun i => ((Fin (q137 (q161.run i)).levels × Bool × Fin (q137 (q161.run i)).copies) × Rack.Col (q137
        (q161.run i)) → Grid (Job.d (q139 (q161.run i)))) × Rack.Pod (q137 (q161.run i)) (q139 (q161.run i))) q184 q183 :); have q186 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q185 :);
        have q187 := (@Transfer.Prog.fits q161.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) (fun ρ => Equiv.Perm (Rack.Cell ρ.1.1.2 ρ.1.2)) (fun ρ =>
        Rack.cellShift ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) q35 (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ =>
        Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) q6) ρ) (HPerm q64) (fun i => ⟨⟨⟨PUnit.unit, q137 (q161.run i)⟩, q139 (q161.run i)⟩, q162 i⟩) q166 q186 :);
        (Transfer.doneBase q161.stage _ q187 :) :); (Transfer.discharge _ _ q35 _ _ q160 q188 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q136 Type (Job E)) q189 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q136 Type Rack) q191 :)
      let q200 := advance ρ
      have q201 := @HEquiv.eval._proof_1 q58 q58 (hearPod q200) (observe a)
      let q216 := HPerm (Packet E)
      have q230 := fun (q202 : ShelfModel.Stage) => have q228 := (fun (q203 : ShelfModel.Sample → Rack) (q204 : Rep q202 rack q203) => have q207 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q203
        (@Transfer.Prog.models_empty q202) q204 :); have q226 := (fun (q205 : ShelfModel.Sample → Job E) (q206 : Rep q202 q6 q205) => have q208 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ q205 q207 q206 :);
        have q209 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q208 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Packet E) _ (fun i => Rack.Packet (q203 i) (q205 i))
        (@Transfer.Prog.models_empty q202) q209 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Packet E) _ (fun i => Rack.Packet (q203 i) (q205 i)) q210 q209 :); have q212 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q211 :); have q225 := (fun (q213 : Reidx q202) (q214 : (i : ShelfModel.Sample) → Rack.Packet (q203 (q213.run i)) (q205 (q213.run i)) ≃ Rack.Packet (q203 (q213.run i)) (q205 (q213.run i)))
        (q215 : Rep q213.stage q200 q214) => have q217 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q203 (q213.run i)) (@Transfer.Prog.models_empty q213.stage) (Rep.reidx q204 q213) :);
        have q218 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ (fun i => q205 (q213.run i)) q217 (Rep.reidx q206 q213) :); have q219 := (Transfer.Prog.models_push _ (fun ρ =>
        Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2) q216 _ q200 _ q214 q218 q215 :); have q220 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q58 _ (fun i => Rack.Pod (q203 (q213.run i)) (q205 (q213.run i)))
        (@Transfer.Prog.models_empty q213.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q218) :); have q221 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q218 :); have q222 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q11 _ q58 _ (fun i => Rack.Pod (q203 (q213.run i)) (q205 (q213.run i))) q220 q221 :); have q223 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q222 :); have q224 := (@Transfer.Prog.fits q213.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × (Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2)) (fun ρ => Equiv.Perm (Rack.Pod ρ.1.1.2 ρ.1.2)) (fun ρ => DFunLike.coe Rack.hearPod ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2) q216 (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
        (fixed Rack) Transfer.Prog.empty rack) q6) q200) (HPerm q58) (fun i => ⟨⟨⟨PUnit.unit, q203 (q213.run i)⟩, q205 (q213.run i)⟩, q214 i⟩) q219 q223 :); (Transfer.doneBase q213.stage _ q224 :) :);
        (Transfer.discharge _ _ q216 _ _ q212 q225 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q202 Type (Job E)) q226 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q202 Type Rack) q228 :)
      have q272 := fun (q231 : ShelfModel.Stage) => have q241 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q231) (@Transfer.tr_std q231 Type Bool) :); have q270 := (fun
        (q232 : ShelfModel.Sample → Rack) (q233 : Rep q231 rack q232) => have q236 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q232 (@Transfer.Prog.models_empty q231) q233 :);
        have q237 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q232 i).levels) (@Transfer.Prog.models_empty q231) q237 :);
        have q239 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Level _ (fun i => Fin (q232 i).levels) (@Transfer.Prog.models_empty q231) q239 :);
        have q242 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Copy _ (fun i => Fin (q232 i).copies) q241 (@Transfer.Prog.rep_readType q231 _ _ _ _ (@Transfer.Prog.models_push q231 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q231) (@Transfer.Prog.rep_read q231 _ _ _ _ _ copyCount._proof_1 _ q236))) :); have q243 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q242 :); have q244 := (Transfer.Prog.models_push _
        (fun ρ => Type) q11 _ q17 _ (fun i => Bool × Fin (q232 i).copies) q240 q243 :); have q245 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q244 :); have q246 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Row _
        (fun i => Fin (q232 i).levels × Bool × Fin (q232 i).copies) (@Transfer.Prog.models_empty q231) q245 :); have q247 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Col _ (fun i => Rack.Col (q232 i)) q246
        (@Transfer.Prog.rep_readType q231 _ _ _ _ q236) :); have q248 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q247 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Axis _ (fun i => (Fin
        (q232 i).levels × Bool × Fin (q232 i).copies) × Rack.Col (q232 i)) (@Transfer.Prog.models_empty q231) q248 :); have q268 := (fun (q234 : ShelfModel.Sample → Job E) (q235 : Rep q231 q6 q234) =>
        have q250 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ q234 (@Transfer.Prog.models_empty q231) q235 :); have q251 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q250 :);
        have q252 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Job.d (q234 i)) (@Transfer.Prog.models_empty q231) q251 :); have q253 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q252 :);
        have q254 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i => Grid (Job.d (q234 i))) q249 q253 :); have q255 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q254 :); have q267 := (fun
        (q256 : Reidx q231) (q257 : (i : ShelfModel.Sample) → (Fin (q232 (q256.run i)).levels × Bool × Fin (q232 (q256.run i)).copies) × Rack.Col (q232 (q256.run i)) → Grid (Job.d (q234 (q256.run i)))) (q258 : Rep q256.stage ρ q257) =>
        have q259 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q232 (q256.run i)) (@Transfer.Prog.models_empty q256.stage) (Rep.reidx q233 q256) :); have q260 := (Transfer.Prog.models_push _ (fun ρ =>
        Job E) (fixed (Job E)) _ q6 _ (fun i => q234 (q256.run i)) q259 (Rep.reidx q235 q256) :); have q261 := (Transfer.Prog.models_push _ (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid
        (Job.d ρ.2)) q35 _ ρ _ q257 q260 q258 :); have q262 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Packet E) _ (fun i => Rack.Packet (q232 (q256.run i)) (q234 (q256.run i))) (@Transfer.Prog.models_empty q256.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q260) :); have q263 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Packet ρ.1.2 ρ.2) _ _ q260 :); have q264 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ (Packet E) _ (fun i =>
        Rack.Packet (q232 (q256.run i)) (q234 (q256.run i))) q262 q263 :); have q265 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q264 :); have q266 := (@Transfer.Prog.fits q256.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) (fun ρ => Equiv.Perm (Rack.Packet ρ.1.1.2 ρ.1.2)) (fun ρ => Rack.advance ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) q35 (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E))
        (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) q6) ρ) q216 (fun i => ⟨⟨⟨PUnit.unit, q232 (q256.run i)⟩, q234 (q256.run i)⟩, q257 i⟩) q261 q265 :); (Transfer.doneBase q256.stage _ q266 :) :);
        (Transfer.discharge _ _ q35 _ _ q255 q267 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q231 Type (Job E)) q268 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q231 Type Rack) q270 :)
      have q322 := fun (q279 : ShelfModel.Stage) => have q289 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q279) (@Transfer.tr_std q279 Type Bool) :); have q320 := (fun
        (q280 : ShelfModel.Sample → Rack) (q281 : Rep q279 rack q280) => have q284 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q280 (@Transfer.Prog.models_empty q279) q281 :);
        have q285 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q284 :); have q286 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q280 i).levels) (@Transfer.Prog.models_empty q279) q285 :);
        have q287 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q286 :); have q288 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Level _ (fun i => Fin (q280 i).levels) (@Transfer.Prog.models_empty q279) q287 :);
        have q290 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Copy _ (fun i => Fin (q280 i).copies) q289 (@Transfer.Prog.rep_readType q279 _ _ _ _ (@Transfer.Prog.models_push q279 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q279) (@Transfer.Prog.rep_read q279 _ _ _ _ _ copyCount._proof_1 _ q284))) :); have q291 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q290 :); have q292 := (Transfer.Prog.models_push _
        (fun ρ => Type) q11 _ q17 _ (fun i => Bool × Fin (q280 i).copies) q288 q291 :); have q293 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q292 :); have q294 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Row _
        (fun i => Fin (q280 i).levels × Bool × Fin (q280 i).copies) (@Transfer.Prog.models_empty q279) q293 :); have q295 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Col _ (fun i => Rack.Col (q280 i)) q294
        (@Transfer.Prog.rep_readType q279 _ _ _ _ q284) :); have q296 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q295 :); have q297 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Axis _ (fun i => (Fin
        (q280 i).levels × Bool × Fin (q280 i).copies) × Rack.Col (q280 i)) (@Transfer.Prog.models_empty q279) q296 :); have q318 := (fun (q282 : ShelfModel.Sample → Job E) (q283 : Rep q279 q6 q282) =>
        have q298 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ q282 (@Transfer.Prog.models_empty q279) q283 :); have q299 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q298 :);
        have q300 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Job.d (q282 i)) (@Transfer.Prog.models_empty q279) q299 :); have q301 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q300 :);
        have q302 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i => Grid (Job.d (q282 i))) q297 q301 :); have q303 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q302 :);
        have q304 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q35 _ (fun i => (Fin (q280 i).levels × Bool × Fin (q280 i).copies) × Rack.Col (q280 i) → Grid (Job.d (q282 i))) (@Transfer.Prog.models_empty q279) q303 :);
        have q305 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ q282 q284 q283 :); have q306 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q305 :); have q307 := (Transfer.Prog.models_push _
        (fun ρ => Type) q11 _ q58 _ (fun i => Rack.Pod (q280 i) (q282 i)) q304 q306 :); have q308 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q307 :); have q317 := (fun (q309 : Reidx q279)
        (q310 : (i : ShelfModel.Sample) → ((Fin (q280 (q309.run i)).levels × Bool × Fin (q280 (q309.run i)).copies) × Rack.Col (q280 (q309.run i)) → Grid (Job.d (q282 (q309.run i)))) × Rack.Pod (q280 (q309.run i)) (q282 (q309.run i)))
        (q311 : Rep q309.stage a q310) => have q312 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q280 (q309.run i)) (@Transfer.Prog.models_empty q309.stage) (Rep.reidx q281 q309) :);
        have q313 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ (fun i => q282 (q309.run i)) q312 (Rep.reidx q283 q309) :); have q314 := (Transfer.Prog.models_push _ (fun ρ =>
        ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) q64 _ a _ q310 q313 q311 :); have q315 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q313 :);
        have q316 := (@Transfer.Prog.fits q309.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2)
        (fun ρ => Rack.observe ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) q64 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) q6) a) q58 (fun i => ⟨⟨⟨PUnit.unit, q280 (q309.run i)⟩, q282
        (q309.run i)⟩, q310 i⟩) q314 q315 :); (Transfer.doneBase q309.stage _ q316 :) :); (Transfer.discharge _ _ q64 _ _ q308 q317 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q279 Type (Job E)) q318 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q279 Type Rack) q320 :)
      have q336 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q334 := (fun
        (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q10 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Copy _ (fun i => Fin (q2 i).copies) q14 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q7))) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q17 _ (fun i =>
        Bool × Fin (q2 i).copies) q12 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Row _ (fun i => Fin (q2 i).levels × Bool × Fin
        (q2 i).copies) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Col _ (fun i => Rack.Col (q2 i)) q20 (@Transfer.Prog.rep_readType q1 _ _ _ _ q7) :);
        have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Axis _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i))
        (@Transfer.Prog.models_empty q1) q22 :); have q332 := (fun (q4 : ShelfModel.Sample → Job E) (q5 : Rep q1 q6 q4) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ q4
        (@Transfer.Prog.models_empty q1) q5 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Job.d (q4 i))
        (@Transfer.Prog.models_empty q1) q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i => Grid (Job.d (q4 i))) q23 q28 :);
        have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q331 := (fun (q32 : Reidx q1) (q33 : (i : ShelfModel.Sample) → (Fin (q2 (q32.run i)).levels × Bool × Fin (q2 (q32.run i)).copies) × Rack.Col (q2
        (q32.run i)) → Grid (Job.d (q4 (q32.run i)))) (q34 : Rep q32.stage ρ q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q32.run i)).levels) (@Transfer.Prog.models_empty q32.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx q1 _ _ _ q2 q3 q32))) :); have q37 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Level _ (fun i => Fin (q2 (q32.run i)).levels) (@Transfer.Prog.models_empty q32.stage) q37 :); have q39 := (Transfer.Prog.models_push _
        (fun ρ => Type) q11 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage Type Bool) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2
        (q32.run i)).copies) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q32))) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Copy _ (fun i => Fin (q2 (q32.run i)).copies) q39 q41 :);
        have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q17 _ (fun i => Bool × Fin (q2 (q32.run i)).copies) q38 q43 :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Row _ (fun i => Fin (q2 (q32.run i)).levels × Bool × Fin (q2 (q32.run i)).copies)
        (@Transfer.Prog.models_empty q32.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Col _ (fun i => Rack.Col (q2 (q32.run i))) q46 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx q1 _ _ _ q2 q3 q32))) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q11 _ Axis _ (fun i => (Fin (q2 (q32.run i)).levels × Bool × Fin (q2 (q32.run i)).copies) × Rack.Col (q2 (q32.run i))) (@Transfer.Prog.models_empty q32.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q26 _ (fun i => Job.d (q4 (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _
        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx q1 _ _ q6 q4 q5 q32))) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i =>
        Grid (Job.d (q4 (q32.run i)))) q49 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q35 _ (fun i => (Fin (q2
        (q32.run i)).levels × Bool × Fin (q2 (q32.run i)).copies) × Rack.Col (q2 (q32.run i)) → Grid (Job.d (q4 (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Rack)
        (fixed Rack) _ rack _ (fun i => q2 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q3 q32) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ (fun i => q4 (q32.run i)) q55
        (Rep.reidx q5 q32) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q56 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q58 _ (fun i => Rack.Pod (q2 (q32.run i)) (q4
        (q32.run i))) q54 q57 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q330 := (fun (q61 : Reidx q32.stage) (q62 : (i : ShelfModel.Sample) → ((Fin (q2 (q32.run (q61.run i))).levels × Bool × Fin
        (q2 (q32.run (q61.run i))).copies) × Rack.Col (q2 (q32.run (q61.run i))) → Grid (Job.d (q4 (q32.run (q61.run i))))) × Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))) (q63 : Rep q61.stage a q62) =>
        have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q32.run (q61.run i))).levels) (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q32) q61))) :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Level _ (fun i => Fin (q2 (q32.run (q61.run i))).levels) (@Transfer.Prog.models_empty q61.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q11 _ q13 _ (fun i => Bool) (@Transfer.Prog.models_empty q61.stage) (@Transfer.tr_std q61.stage Type Bool) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q32.run
        (q61.run i))).copies) (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q61.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q32) q61))) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Copy _ (fun i => Fin (q2 (q32.run
        (q61.run i))).copies) q113 q115 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q17 _ (fun i => Bool × Fin (q2 (q32.run
        (q61.run i))).copies) q112 q117 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Row _ (fun i => Fin (q2 (q32.run
        (q61.run i))).levels × Bool × Fin (q2 (q32.run (q61.run i))).copies) (@Transfer.Prog.models_empty q61.stage) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Col _ (fun i => Rack.Col (q2 (q32.run
        (q61.run i)))) q120 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q32) q61))) :);
        have q122 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ Axis _ (fun i => (Fin (q2 (q32.run (q61.run i))).levels × Bool × Fin (q2 (q32.run
        (q61.run i))).copies) × Rack.Col (q2 (q32.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Job.d (q4 (q32.run (q61.run i))))
        (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q61.stage) (@Rep.reidx _ _ _ q6 _
        (Rep.reidx q5 q32) q61))) :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q29 _ (fun i => Grid (Job.d (q4 (q32.run
        (q61.run i))))) q123 q125 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q35 _ (fun i => (Fin (q2 (q32.run
        (q61.run i))).levels × Bool × Fin (q2 (q32.run (q61.run i))).copies) × Rack.Col (q2 (q32.run (q61.run i))) → Grid (Job.d (q4 (q32.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q127 :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q32.run (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q3 q32) q61) :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => Job E) (fixed (Job E)) _ q6 _ (fun i => q4 (q32.run (q61.run i))) q129 (Rep.reidx (Rep.reidx q5 q32) q61) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Rack.Pod ρ.1.2 ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q58 _ (fun i => Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))) q128 q131 :);
        have q133 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q64 _ (fun i => ((Fin (q2 (q32.run (q61.run i))).levels × Bool × Fin (q2 (q32.run
        (q61.run i))).copies) × Rack.Col (q2 (q32.run (q61.run i))) → Grid (Job.d (q4 (q32.run (q61.run i))))) × Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) q133 :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q64 _ (fun i => ((Fin (q2 (q32.run (q61.run i))).levels × Bool × Fin (q2 (q32.run (q61.run i))).copies) × Rack.Col (q2 (q32.run (q61.run i))) → Grid (Job.d (q4 (q32.run
        (q61.run i))))) × Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))) q134 q133 :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q193) _ (@Transfer.Prog.models_push _ _ _ q35 _ ρ _ _ q130
        (@Rep.reidx _ q35 _ ρ q33 q34 q61)) :); have q195 := (@Transfer.Prog.models_push q61.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q64 q64) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty q64) q64) (cellShift ρ) (fun i => ⟨⟨PUnit.unit, ((Fin (q2 (q32.run (q61.run i))).levels × Bool × Fin (q2 (q32.run (q61.run i))).copies) × Rack.Col (q2
        (q32.run (q61.run i))) → Grid (Job.d (q4 (q32.run (q61.run i))))) × Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))⟩, ((Fin (q2 (q32.run (q61.run i))).levels × Bool × Fin (q2 (q32.run (q61.run i))).copies) × Rack.Col
        (q2 (q32.run (q61.run i))) → Grid (Job.d (q4 (q32.run (q61.run i))))) × Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))⟩) (fun i => Rack.cellShift (q33 (q61.run i))) q135 q194 :);
        have q196 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q64 _ a _ q62 q195 q63 :); have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q64 q64 (cellShift ρ) a) _ q196 :);
        have q198 := (@Transfer.Prog.models_push q61.stage ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) q64 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) q6) q98 (fun i => ⟨⟨PUnit.unit, q2 (q32.run (q61.run i))⟩, q4 (q32.run (q61.run i))⟩)
        (fun i => DFunLike.coe (Rack.cellShift (q33 (q61.run i))) (q62 i)) q130 q197 :); have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q109) _ q198 :); have q273 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q272) _ (@Transfer.Prog.models_push _ _ _ q35 _ ρ _ _ q130 (@Rep.reidx _ q35 _ ρ q33 q34 q61)) :); have q274 := (@Transfer.Prog.models_push q61.stage ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ =>
        Rack.Packet ρ.1.2 ρ.2 ≃ Rack.Packet ρ.1.2 ρ.2) q216 (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) (fixed (Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) q6) q200
        (fun i => ⟨⟨PUnit.unit, q2 (q32.run (q61.run i))⟩, q4 (q32.run (q61.run i))⟩) (fun i => Rack.advance (q33 (q61.run i))) q130 q273 :); have q275 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q230) _ q274 :);
        have q276 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q58 _ (fun i => Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) q131 :);
        have q277 := (Transfer.Prog.models_push _ (fun ρ => Type) q11 _ q58 _ (fun i => Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))) q276 q131 :); have q278 := (@Transfer.Prog.models_push q61.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q58 q58) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty q58) q58)
        (hearPod q200) (fun i => ⟨⟨PUnit.unit, Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))⟩, Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))⟩) (fun i => DFunLike.coe Rack.hearPod (Rack.advance (q33
        (q61.run i)))) q277 q275 :); have q323 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q322) _ (@Transfer.Prog.models_push _ _ _ q64 _ a _ q62 q130 q63) :); have q324 := (@Transfer.Prog.models_push q61.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q58 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q58 q58) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q11 Transfer.Prog.empty q58) q58) (hearPod q200)) (observe a) (fun i => ⟨⟨⟨PUnit.unit, Rack.Pod (q2 (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))⟩, Rack.Pod (q2
        (q32.run (q61.run i))) (q4 (q32.run (q61.run i)))⟩, DFunLike.coe Rack.hearPod (Rack.advance (q33 (q61.run i)))⟩) (fun i => Rack.observe (q62 i)) q278 q323 :); have q325 := (Transfer.tr_eq _ _ (observe q98) (HEquiv.eval
        (hearPod q200) (observe a)) _ _ q199 (Transfer.Prog.rep_read _ _ _ _ _ q201 _ q324) :); have q328 := (fun (q326 : ShelfModel.Sample) => q0 (q2 (q32.run (q61.run q326))) (q4 (q32.run (q61.run q326))) (q33 (q61.run q326))
        (q62 q326) :); (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q325 q328) :) :); (Transfer.discharge _ _ q64 _ _ q60 q330 :) :); (Transfer.discharge _ _ q35 _ _ q31 q331 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type (Job E)) q332 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q334 :)
      exact Transfer.doneClose _ _ q336); clear ρ a; intro capture capture ρ a); exact Rack.observe_cellShift ..

@[simp] theorem fst_packCell (ρ : Registry E) (ω : Pod E) :
    ifst (packCell ρ ω) = ρ := by (suffices q0 : ∀ (capture : Rack), ∀ (x5 : Job E), ∀ (x6 : (Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid (Job.d x5)), ∀ (x7 : Rack.Pod capture x5), @Eq
                                     ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid (Job.d x5)) (@Prod.fst ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid (Job.d x5))
                                     (Rack.Pod capture x5) (Rack.packCell x6 x7)) x6 from (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let q4 := fixed Rack
                                      let q7 := fixed (Job E)
                                      let q8 := job E
                                      let q13 := GermKit.U.standard Type
                                      let q18 := ProdObj (fixed Bool) Copy
                                      let q34 := Registry E
                                      let q41 := Pod E
                                      have q127 := fun (q65 : ShelfModel.Stage) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q65)
                                        (@Transfer.tr_std q65 Type Bool) :); have q125 := (fun (q66 : ShelfModel.Sample → Rack) (q67 : Rep q65 rack q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q66
                                        (@Transfer.Prog.models_empty q65) q67 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _
                                        (fun i => (q66 i).levels) (@Transfer.Prog.models_empty q65) q71 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q13 _ Level _ (fun i => Fin (q66 i).levels) (@Transfer.Prog.models_empty q65) q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q66 i).copies) q75
                                        (@Transfer.Prog.rep_readType q65 _ _ _ _ (@Transfer.Prog.models_push q65 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q65)
                                        (@Transfer.Prog.rep_read q65 _ _ _ _ _ copyCount._proof_1 _ q70))) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q13 _ q18 _ (fun i => Bool × Fin (q66 i).copies) q74 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q13 _ Row _ (fun i => Fin (q66 i).levels × Bool × Fin (q66 i).copies) (@Transfer.Prog.models_empty q65) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i =>
                                        Rack.Col (q66 i)) q80 (@Transfer.Prog.rep_readType q65 _ _ _ _ q70) :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q13 _ Axis _ (fun i => (Fin (q66 i).levels × Bool × Fin (q66 i).copies) × Rack.Col (q66 i)) (@Transfer.Prog.models_empty q65) q82 :); have q123 := (fun (q68 : ShelfModel.Sample → Job E)
                                        (q69 : Rep q65 q8 q68) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ q68 (@Transfer.Prog.models_empty q65) q69 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (masterN._proof_1 E) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q68 i)) (@Transfer.Prog.models_empty q65) q85 :);
                                        have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => Grid (Job.d (q68 i))) q83 q87 :);
                                        have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q88 :); have q122 := (fun (q90 : Reidx q65) (q91 : (i : ShelfModel.Sample) → (Fin (q66 (q90.run i)).levels × Bool × Fin (q66
                                        (q90.run i)).copies) × Rack.Col (q66 (q90.run i)) → Grid (Job.d (q68 (q90.run i)))) (q92 : Rep q90.stage ρ q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q66
                                        (q90.run i)) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx q67 q90) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q68 (q90.run i)) q93 (Rep.reidx q69 q90) :);
                                        have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q94 :); have q121 := (fun (q96 : Reidx q90.stage) (q97 : (i : ShelfModel.Sample) → Rack.Pod (q66 (q90.run (q96.run i))) (q68
                                        (q90.run (q96.run i)))) (q98 : Rep q96.stage ω q97) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q66 (q90.run (q96.run i))) (@Transfer.Prog.models_empty q96.stage)
                                        (Rep.reidx (Rep.reidx q67 q90) q96) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q68 (q90.run (q96.run i))) q99 (Rep.reidx (Rep.reidx q69 q90) q96) :);
                                        have q101 := (Transfer.Prog.models_push _ (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) q34 _ ρ _ (fun i => q91 (q96.run i)) q100 (Rep.reidx q92 q96) :);
                                        have q102 := (Transfer.Prog.models_push _ (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) q41 _ ω _ q97 q101 q98 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Level _ (fun i => Fin (q66
                                        (q90.run (q96.run i))).levels) (@Transfer.Prog.models_empty q96.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                        (@Transfer.Prog.models_empty q96.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q99))) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i =>
                                        Bool) (@Transfer.Prog.models_empty q96.stage) (@Transfer.tr_std q96.stage Type Bool) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q66 (q90.run
                                        (q96.run i))).copies) q104 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q96.stage)
                                        (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q99))) :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q13 _ q18 _ (fun i => Bool × Fin (q66 (q90.run (q96.run i))).copies) q103 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q107 :);
                                        have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q66 (q90.run (q96.run i))).levels × Bool × Fin (q66 (q90.run (q96.run i))).copies)
                                        (@Transfer.Prog.models_empty q96.stage) q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q66 (q90.run (q96.run i)))) q109
                                        (@Transfer.Prog.rep_readType _ _ _ _ _ q99) :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _
                                        (fun i => (Fin (q66 (q90.run (q96.run i))).levels × Bool × Fin (q66 (q90.run (q96.run i))).copies) × Rack.Col (q66 (q90.run (q96.run i)))) (@Transfer.Prog.models_empty q96.stage) q111 :);
                                        have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q68 (q90.run (q96.run i)))) (@Transfer.Prog.models_empty q96.stage)
                                        (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q96.stage) (Rep.reidx (Rep.reidx q69 q90) q96))) :);
                                        have q114 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => Grid (Job.d (q68 (q90.run
                                        (q96.run i))))) q112 q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q34 _ (fun i => (Fin (q66
                                        (q90.run (q96.run i))).levels × Bool × Fin (q66 (q90.run (q96.run i))).copies) × Rack.Col (q66 (q90.run (q96.run i))) → Grid (Job.d (q68 (q90.run (q96.run i)))))
                                        (@Transfer.Prog.models_empty q96.stage) q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => Rack.Pod (q66 (q90.run (q96.run i))) (q68 (q90.run (q96.run i)))) q117
                                        (@Transfer.Prog.rep_readType _ _ _ _ _ q100) :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q118 :); have q120 := (@Transfer.Prog.fits q96.stage
                                        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) × Rack.Pod ρ.1.1.2 ρ.1.2) (fun ρ => Rack.Cell ρ.1.1.1.2 ρ.1.1.2)
                                        (fun ρ => Rack.packCell ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) (fun ρ =>
                                        Rack.Pod ρ.1.1.2 ρ.1.2) q41 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) q34
                                        (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q4 Transfer.Prog.empty rack) q8) ρ) ω) (Cell E) (fun i => ⟨⟨⟨⟨PUnit.unit, q66 (q90.run
                                        (q96.run i))⟩, q68 (q90.run (q96.run i))⟩, q91 (q96.run i)⟩, q97 i⟩) q102 q119 :); (Transfer.doneBase q96.stage _ q120 :) :); (Transfer.discharge _ _ q41 _ _ q95 q121 :) :);
                                        (Transfer.discharge _ _ q34 _ _ q89 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type (Job E)) q123 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type Rack) q125 :)
                                      have q142 := fun (q1 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                        (@Transfer.tr_std q1 Type Bool) :); have q140 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2
                                        (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _
                                        (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Type) q13 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q2 i).copies) q15
                                        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q9))) :);
                                        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q18 _ (fun i => Bool × Fin (q2 i).copies) q14 q17 :);
                                        have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q2 i).levels × Bool × Fin
                                        (q2 i).copies) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q2 i)) q21
                                        (@Transfer.Prog.rep_readType q1 _ _ _ _ q9) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _
                                        (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) q23 :); have q138 := (fun (q5 : ShelfModel.Sample → Job E) (q6 : Rep q1 q8 q5) =>
                                        have q25 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q25 :);
                                        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q5 i)) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        Grid ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => Grid (Job.d (q5 i))) q24 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        ρ.1.2 → ρ.2) _ _ q29 :); have q137 := (fun (q31 : Reidx q1) (q32 : (i : ShelfModel.Sample) → (Fin (q2 (q31.run i)).levels × Bool × Fin (q2 (q31.run i)).copies) × Rack.Col (q2 (q31.run i)) → Grid
                                        (Job.d (q5 (q31.run i)))) (q33 : Rep q31.stage ρ q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q31.run i)) (@Transfer.Prog.models_empty q31.stage)
                                        (Rep.reidx q3 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q5 (q31.run i)) q35 (Rep.reidx q6 q31) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        Rack.Pod ρ.1.2 ρ.2) _ _ q36 :); have q136 := (fun (q38 : Reidx q31.stage) (q39 : (i : ShelfModel.Sample) → Rack.Pod (q2 (q31.run (q38.run i))) (q5 (q31.run (q38.run i))))
                                        (q40 : Rep q38.stage ω q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q31.run (q38.run i))).levels) (@Transfer.Prog.models_empty q38.stage)
                                        (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ _ _
                                        (Rep.reidx q3 q31) q38))) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Level _ (fun i => Fin (q2 (q31.run
                                        (q38.run i))).levels) (@Transfer.Prog.models_empty q38.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool)
                                        (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage Type Bool) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q31.run
                                        (q38.run i))).copies) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                        (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q3 q31) q38))) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q46 :);
                                        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q2 (q31.run (q38.run i))).copies) q45 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q18 _ (fun i => Bool × Fin (q2 (q31.run (q38.run i))).copies) q44 q49 :);
                                        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q2 (q31.run
                                        (q38.run i))).levels × Bool × Fin (q2 (q31.run (q38.run i))).copies) (@Transfer.Prog.models_empty q38.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i =>
                                        Rack.Col (q2 (q31.run (q38.run i)))) q52 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ _ _
                                        (Rep.reidx q3 q31) q38))) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _ (fun i => (Fin (q2
                                        (q31.run (q38.run i))).levels × Bool × Fin (q2 (q31.run (q38.run i))).copies) × Rack.Col (q2 (q31.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q54 :);
                                        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q5 (q31.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                        (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q7 _ q8 _ (Rep.reidx q6 q31) q38))) :);
                                        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => Grid (Job.d (q5 (q31.run
                                        (q38.run i))))) q55 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q34 _ (fun i => (Fin (q2
                                        (q31.run (q38.run i))).levels × Bool × Fin (q2 (q31.run (q38.run i))).copies) × Rack.Col (q2 (q31.run (q38.run i))) → Grid (Job.d (q5 (q31.run (q38.run i)))))
                                        (@Transfer.Prog.models_empty q38.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q31.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage)
                                        (Rep.reidx (Rep.reidx q3 q31) q38) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q5 (q31.run (q38.run i))) q61 (Rep.reidx (Rep.reidx q6 q31) q38) :);
                                        have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => Rack.Pod (q2 (q31.run (q38.run i)))
                                        (q5 (q31.run (q38.run i)))) q60 q63 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q127) _ (@Transfer.Prog.models_push _ _ _ q41 _ ω _ q39
                                        (@Transfer.Prog.models_push _ _ _ q34 _ ρ _ _ q62 (@Rep.reidx _ q34 _ ρ q32 q33 q38)) q40) :); have q129 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                        ρ.1.2 × ρ.2) (ProdObj q34 q41) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q34) q41) (packCell ρ ω) (fun i =>
                                        ⟨⟨PUnit.unit, (Fin (q2 (q31.run (q38.run i))).levels × Bool × Fin (q2 (q31.run (q38.run i))).copies) × Rack.Col (q2 (q31.run (q38.run i))) → Grid (Job.d (q5 (q31.run (q38.run i))))⟩, Rack.Pod (q2
                                        (q31.run (q38.run i))) (q5 (q31.run (q38.run i)))⟩) (fun i => Rack.packCell (q32 (q38.run i)) (q39 i)) q64 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q34 q41
                                        (packCell ρ ω)) _ q129 :); have q131 := (Transfer.tr_eq _ _ (ifst (packCell ρ ω)) _ _ _ q130 (@Rep.reidx _ q34 _ ρ q32 q33 q38) :); have q134 := (fun (q132 : ShelfModel.Sample) => q0 (q2 (q31.run
                                        (q38.run q132))) (q5 (q31.run (q38.run q132))) (q32 (q38.run q132)) (q39 q132) :); (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q131 q134) :) :); (Transfer.discharge _ _ q41 _ _ q37 q136 :) :);
                                        (Transfer.discharge _ _ q34 _ _ q30 q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q138 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q140 :)
                                      exact Transfer.doneClose _ _ q142); clear ρ ω; intro capture capture ρ ω); rfl

@[simp] theorem observe_packCell (ρ : Registry E) (ω : Pod E) :
    observe (packCell ρ ω) = ω := by (suffices q0 : ∀ (capture : Rack) (capture_1 : Job E) (ρ : (Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid (Job.d capture_1)) (ω : Rack.Pod capture capture_1), Rack.observe
                                        (Rack.packCell ρ ω) = ω from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q4 := fixed Rack
                                         let q7 := fixed (Job E)
                                         let q8 := job E
                                         let q13 := GermKit.U.standard Type
                                         let q18 := ProdObj (fixed Bool) Copy
                                         let q34 := Registry E
                                         let q41 := Pod E
                                         let q75 := packCell ρ ω
                                         let q80 := Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q4 Transfer.Prog.empty rack) q8
                                         have q87 := fun (q42 : ShelfModel.Stage) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q42)
                                           (@Transfer.tr_std q42 Type Bool) :); have q85 := (fun (q43 : ShelfModel.Sample → Rack) (q44 : Rep q42 rack q43) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q43
                                           (@Transfer.Prog.models_empty q42) q44 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _
                                           (fun i => (q43 i).levels) (@Transfer.Prog.models_empty q42) q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q13 _ Level _ (fun i => Fin (q43 i).levels) (@Transfer.Prog.models_empty q42) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q43 i).copies) q52
                                           (@Transfer.Prog.rep_readType q42 _ _ _ _ (@Transfer.Prog.models_push q42 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42)
                                           (@Transfer.Prog.rep_read q42 _ _ _ _ _ copyCount._proof_1 _ q47))) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _
                                           (fun ρ => Type) q13 _ q18 _ (fun i => Bool × Fin (q43 i).copies) q51 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _
                                           (fun ρ => Type) q13 _ Row _ (fun i => Fin (q43 i).levels × Bool × Fin (q43 i).copies) (@Transfer.Prog.models_empty q42) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _
                                           (fun i => Rack.Col (q43 i)) q57 (@Transfer.Prog.rep_readType q42 _ _ _ _ q47) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :);
                                           have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _ (fun i => (Fin (q43 i).levels × Bool × Fin (q43 i).copies) × Rack.Col (q43 i)) (@Transfer.Prog.models_empty q42) q59 :);
                                           have q83 := (fun (q45 : ShelfModel.Sample → Job E) (q46 : Rep q42 q8 q45) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ q45 (@Transfer.Prog.models_empty q42) q46 :);
                                           have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q45 i))
                                           (@Transfer.Prog.models_empty q42) q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _
                                           (fun i => Grid (Job.d (q45 i))) q60 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q34 _
                                           (fun i => (Fin (q43 i).levels × Bool × Fin (q43 i).copies) × Rack.Col (q43 i) → Grid (Job.d (q45 i))) (@Transfer.Prog.models_empty q42) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Job E) q7 _ q8 _ q45 q47 q46 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i =>
                                           Rack.Pod (q43 i) (q45 i)) q67 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q70 :); have q82 := (fun (q72 : Reidx q42) (q73 : (i : ShelfModel.Sample) → ((Fin (q43
                                           (q72.run i)).levels × Bool × Fin (q43 (q72.run i)).copies) × Rack.Col (q43 (q72.run i)) → Grid (Job.d (q45 (q72.run i)))) × Rack.Pod (q43 (q72.run i)) (q45 (q72.run i)))
                                           (q74 : Rep q72.stage q75 q73) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q43 (q72.run i)) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx q44 q72) :);
                                           have q77 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q45 (q72.run i)) q76 (Rep.reidx q46 q72) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
                                           ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (Cell E) _ q75 _ q73 q77 q74 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           Rack.Pod ρ.1.2 ρ.2) _ _ q77 :); have q81 := (@Transfer.Prog.fits q72.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid
                                           (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) (fun ρ => Rack.observe ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ =>
                                           ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (Cell E) q80 q75) q41 (fun i => ⟨⟨⟨PUnit.unit, q43 (q72.run i)⟩, q45
                                           (q72.run i)⟩, q73 i⟩) q78 q79 :); (Transfer.doneBase q72.stage _ q81 :) :); (Transfer.discharge _ _ (Cell E) _ _ q71 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type
                                           (Job E)) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Rack) q85 :)
                                         have q150 := fun (q88 : ShelfModel.Stage) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q88)
                                           (@Transfer.tr_std q88 Type Bool) :); have q148 := (fun (q89 : ShelfModel.Sample → Rack) (q90 : Rep q88 rack q89) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q89
                                           (@Transfer.Prog.models_empty q88) q90 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _
                                           (fun i => (q89 i).levels) (@Transfer.Prog.models_empty q88) q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q13 _ Level _ (fun i => Fin (q89 i).levels) (@Transfer.Prog.models_empty q88) q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q89 i).copies) q98
                                           (@Transfer.Prog.rep_readType q88 _ _ _ _ (@Transfer.Prog.models_push q88 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q88)
                                           (@Transfer.Prog.rep_read q88 _ _ _ _ _ copyCount._proof_1 _ q93))) :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _
                                           (fun ρ => Type) q13 _ q18 _ (fun i => Bool × Fin (q89 i).copies) q97 q100 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q101 :);
                                           have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q89 i).levels × Bool × Fin (q89 i).copies) (@Transfer.Prog.models_empty q88) q102 :);
                                           have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q89 i)) q103 (@Transfer.Prog.rep_readType q88 _ _ _ _ q93) :); have q105 := (Transfer.Prog.rep_readType _
                                           (fun ρ => ρ.1.2 × ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _ (fun i => (Fin (q89 i).levels × Bool × Fin (q89 i).copies) × Rack.Col (q89 i))
                                           (@Transfer.Prog.models_empty q88) q105 :); have q146 := (fun (q91 : ShelfModel.Sample → Job E) (q92 : Rep q88 q8 q91) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ q91
                                           (@Transfer.Prog.models_empty q88) q92 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                           (masterN E) _ (fun i => Job.d (q91 i)) (@Transfer.Prog.models_empty q88) q108 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q109 :);
                                           have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => Grid (Job.d (q91 i))) q106 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           ρ.1.2 → ρ.2) _ _ q111 :); have q145 := (fun (q113 : Reidx q88) (q114 : (i : ShelfModel.Sample) → (Fin (q89 (q113.run i)).levels × Bool × Fin (q89 (q113.run i)).copies) × Rack.Col (q89
                                           (q113.run i)) → Grid (Job.d (q91 (q113.run i)))) (q115 : Rep q113.stage ρ q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q89 (q113.run i))
                                           (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q90 q113) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q91 (q113.run i)) q116 (Rep.reidx q92 q113) :);
                                           have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q117 :); have q144 := (fun (q119 : Reidx q113.stage) (q120 : (i : ShelfModel.Sample) → Rack.Pod (q89 (q113.run
                                           (q119.run i))) (q91 (q113.run (q119.run i)))) (q121 : Rep q119.stage ω q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q89 (q113.run (q119.run i)))
                                           (@Transfer.Prog.models_empty q119.stage) (Rep.reidx (Rep.reidx q90 q113) q119) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q91 (q113.run (q119.run i))) q122
                                           (Rep.reidx (Rep.reidx q92 q113) q119) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) q34 _ ρ _ (fun i =>
                                           q114 (q119.run i)) q123 (Rep.reidx q115 q119) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) q41 _ ω _ q120 q124 q121 :); have q126 := (Transfer.Prog.models_push _
                                           (fun ρ => Type) q13 _ Level _ (fun i => Fin (q89 (q113.run (q119.run i))).levels) (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                           (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q122))) :); have q127 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q119.stage) (@Transfer.tr_std q119.stage Type Bool) :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q13 _ Copy _ (fun i => Fin (q89 (q113.run (q119.run i))).copies) q127 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                           (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q122))) :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q128 :);
                                           have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q18 _ (fun i => Bool × Fin (q89 (q113.run (q119.run i))).copies) q126 q129 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           ρ.1.2 × ρ.2) _ _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q89 (q113.run (q119.run i))).levels × Bool × Fin (q89 (q113.run (q119.run i))).copies)
                                           (@Transfer.Prog.models_empty q119.stage) q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q89 (q113.run (q119.run i)))) q132
                                           (@Transfer.Prog.rep_readType _ _ _ _ _ q122) :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q13 _ Axis _ (fun i => (Fin (q89 (q113.run (q119.run i))).levels × Bool × Fin (q89 (q113.run (q119.run i))).copies) × Rack.Col (q89 (q113.run (q119.run i))))
                                           (@Transfer.Prog.models_empty q119.stage) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q91 (q113.run (q119.run i))))
                                           (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q119.stage)
                                           (Rep.reidx (Rep.reidx q92 q113) q119))) :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _
                                           (fun i => Grid (Job.d (q91 (q113.run (q119.run i))))) q135 q137 :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q138 :); have q140 := (Transfer.Prog.models_push _
                                           (fun ρ => Type) q13 _ q34 _ (fun i => (Fin (q89 (q113.run (q119.run i))).levels × Bool × Fin (q89 (q113.run (q119.run i))).copies) × Rack.Col (q89 (q113.run (q119.run i))) → Grid (Job.d (q91
                                           (q113.run (q119.run i))))) (@Transfer.Prog.models_empty q119.stage) q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q41 _ (fun i => Rack.Pod (q89 (q113.run (q119.run i)))
                                           (q91 (q113.run (q119.run i)))) q140 (@Transfer.Prog.rep_readType _ _ _ q80 _ q123) :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q141 :);
                                           have q143 := (@Transfer.Prog.fits q119.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid
                                           (Job.d ρ.2))) × Rack.Pod ρ.1.1.2 ρ.1.2) (fun ρ => Rack.Cell ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Rack.packCell ρ.1.2 ρ.2) (Transfer.Prog.push
                                           ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) q41 (Transfer.Prog.push
                                           ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) q34 q80 ρ) ω) (Cell E) (fun i => ⟨⟨⟨⟨PUnit.unit, q89 (q113.run
                                           (q119.run i))⟩, q91 (q113.run (q119.run i))⟩, q114 (q119.run i)⟩, q120 i⟩) q125 q142 :); (Transfer.doneBase q119.stage _ q143 :) :); (Transfer.discharge _ _ q41 _ _ q118 q144 :) :);
                                           (Transfer.discharge _ _ q34 _ _ q112 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 Type (Job E)) q146 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 Type Rack) q148 :)
                                         have q168 := fun (q1 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                           (@Transfer.tr_std q1 Type Bool) :); have q166 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2
                                           (@Transfer.Prog.models_empty q1) q3 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _
                                           (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                           Type) q13 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q2 i).copies) q15
                                           (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q9))) :);
                                           have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q18 _ (fun i => Bool × Fin (q2 i).copies) q14 q17 :);
                                           have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q2 i).levels × Bool × Fin
                                           (q2 i).copies) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q2 i)) q21
                                           (@Transfer.Prog.rep_readType q1 _ _ _ _ q9) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _
                                           (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) q23 :); have q164 := (fun (q5 : ShelfModel.Sample → Job E) (q6 : Rep q1 q8 q5) =>
                                           have q25 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q25 :);
                                           have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q5 i)) (@Transfer.Prog.models_empty q1) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           Grid ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => Grid (Job.d (q5 i))) q24 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           ρ.1.2 → ρ.2) _ _ q29 :); have q163 := (fun (q31 : Reidx q1) (q32 : (i : ShelfModel.Sample) → (Fin (q2 (q31.run i)).levels × Bool × Fin (q2 (q31.run i)).copies) × Rack.Col (q2 (q31.run i)) → Grid
                                           (Job.d (q5 (q31.run i)))) (q33 : Rep q31.stage ρ q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q31.run i)) (@Transfer.Prog.models_empty q31.stage)
                                           (Rep.reidx q3 q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q5 (q31.run i)) q35 (Rep.reidx q6 q31) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           Rack.Pod ρ.1.2 ρ.2) _ _ q36 :); have q162 := (fun (q38 : Reidx q31.stage) (q39 : (i : ShelfModel.Sample) → Rack.Pod (q2 (q31.run (q38.run i))) (q5 (q31.run (q38.run i))))
                                           (q40 : Rep q38.stage ω q39) => have q151 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q2 (q31.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx
                                           (Rep.reidx q3 q31) q38) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q5 (q31.run (q38.run i))) q151 (Rep.reidx (Rep.reidx q6 q31) q38) :);
                                           have q153 := (Transfer.Prog.models_push _ (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) q34 _ ρ _ (fun i => q32 (q38.run i)) q152
                                           (Rep.reidx q33 q38) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) q41 _ ω _ q39 q153 q40 :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _
                                           (Transfer.doneClose _ _ q150) _ q154 :); have q156 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ =>
                                           ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (Cell E) q80 q75 (fun i => ⟨⟨PUnit.unit, q2 (q31.run (q38.run i))⟩, q5 (q31.run
                                           (q38.run i))⟩) (fun i => Rack.packCell (q32 (q38.run i)) (q39 i)) q152 q155 :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ q156 :); have q160 := (fun
                                           (q158 : ShelfModel.Sample) => q0 (q2 (q31.run (q38.run q158))) (q5 (q31.run (q38.run q158))) (q32 (q38.run q158)) (q39 q158) :); have q161 := (Transfer.finish _ _ (Transfer.tr_eq _ _
                                           (observe q75) _ _ _ q157 q40) q160 :); (Transfer.doneBase q38.stage _ q161 :) :); (Transfer.discharge _ _ q41 _ _ q37 q162 :) :); (Transfer.discharge _ _ q34 _ _ q30 q163 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q166 :)
                                         exact Transfer.doneClose _ _ q168); clear ρ ω; intro capture capture ρ ω); exact Rack.observe_packCell ..

@[simp] theorem packCell_observe (a : Cell E) :
    packCell (ifst a) (observe a) = a := by
  (suffices q0 : ∀ (capture : Rack), ∀ (x4 : Job E), ∀ (x5 : ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid (Job.d x4)) × Rack.Pod capture x4), @Eq
     (((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → Grid (Job.d x4)) × Rack.Pod capture x4) (Rack.packCell x5.1 (Rack.observe x5)) x5 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Rack
      let q7 := fixed (Job E)
      let q8 := job E
      let q13 := GermKit.U.standard Type
      let q18 := ProdObj (fixed Bool) Copy
      let q31 := Registry E
      let q35 := Pod E
      let q96 := Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Job E) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) q4 Transfer.Prog.empty rack) q8
      let q97 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) q31 q96 (ifst a)
      have q105 := fun (q41 : ShelfModel.Stage) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q41) (@Transfer.tr_std q41 Type Bool) :); have q103 := (fun
        (q42 : ShelfModel.Sample → Rack) (q43 : Rep q41 rack q42) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q42 (@Transfer.Prog.models_empty q41) q43 :);
        have q47 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q42 i).levels) (@Transfer.Prog.models_empty q41) q47 :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Level _ (fun i => Fin (q42 i).levels) (@Transfer.Prog.models_empty q41) q49 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q42 i).copies) q51 (@Transfer.Prog.rep_readType q41 _ _ _ _ (@Transfer.Prog.models_push q41 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q41) (@Transfer.Prog.rep_read q41 _ _ _ _ _ copyCount._proof_1 _ q46))) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ q18 _ (fun i => Bool × Fin (q42 i).copies) q50 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin
        (q42 i).levels × Bool × Fin (q42 i).copies) (@Transfer.Prog.models_empty q41) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q42 i)) q56
        (@Transfer.Prog.rep_readType q41 _ _ _ _ q46) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _ (fun i => (Fin
        (q42 i).levels × Bool × Fin (q42 i).copies) × Rack.Col (q42 i)) (@Transfer.Prog.models_empty q41) q58 :); have q101 := (fun (q44 : ShelfModel.Sample → Job E) (q45 : Rep q41 q8 q44) => have q60 := (Transfer.Prog.models_push _
        (fun ρ => Job E) q7 _ q8 _ q44 (@Transfer.Prog.models_empty q41) q45 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _
        (fun i => Job.d (q44 i)) (@Transfer.Prog.models_empty q41) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => Grid
        (Job.d (q44 i))) q59 q63 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q100 := (fun (q66 : Reidx q41) (q67 : (i : ShelfModel.Sample) → (Fin (q42 (q66.run i)).levels × Bool × Fin (q42
        (q66.run i)).copies) × Rack.Col (q42 (q66.run i)) → Grid (Job.d (q44 (q66.run i)))) (q68 : Rep q66.stage (ifst a) q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q42 (q66.run i))
        (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q43 q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q44 (q66.run i)) q69 (Rep.reidx q45 q66) :); have q71 := (Transfer.Prog.rep_readType _
        (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q70 :); have q99 := (fun (q72 : Reidx q66.stage) (q73 : (i : ShelfModel.Sample) → Rack.Pod (q42 (q66.run (q72.run i))) (q44 (q66.run (q72.run i)))) (q74 : Rep q72.stage (observe a) q73) =>
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q42 (q66.run (q72.run i))) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q43 q66) q72) :); have q76 := (Transfer.Prog.models_push _
        (fun ρ => Job E) q7 _ q8 _ (fun i => q44 (q66.run (q72.run i))) q75 (Rep.reidx (Rep.reidx q45 q66) q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid
        (Job.d ρ.2)) q31 _ (ifst a) _ (fun i => q67 (q72.run i)) q76 (Rep.reidx q68 q72) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) q35 _ (observe a) _ q73 q77 q74 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Level _ (fun i => Fin (q42 (q66.run (q72.run i))).levels) (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q75))) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool)
        (@Transfer.Prog.models_empty q72.stage) (@Transfer.tr_std q72.stage Type Bool) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q42 (q66.run (q72.run i))).copies) q80
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q75))) :);
        have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q18 _ (fun i => Bool × Fin (q42 (q66.run (q72.run i))).copies) q79 q82 :);
        have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q42 (q66.run (q72.run i))).levels × Bool × Fin (q42 (q66.run
        (q72.run i))).copies) (@Transfer.Prog.models_empty q72.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q42 (q66.run (q72.run i)))) q85
        (@Transfer.Prog.rep_readType _ _ _ _ _ q75) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _ (fun i => (Fin (q42 (q66.run
        (q72.run i))).levels × Bool × Fin (q42 (q66.run (q72.run i))).copies) × Rack.Col (q42 (q66.run (q72.run i)))) (@Transfer.Prog.models_empty q72.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (masterN E) _ (fun i => Job.d (q44 (q66.run (q72.run i)))) (@Transfer.Prog.models_empty q72.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _
        (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q45 q66) q72))) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _
        (fun i => Grid (Job.d (q44 (q66.run (q72.run i))))) q88 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q31 _ (fun i => (Fin (q42
        (q66.run (q72.run i))).levels × Bool × Fin (q42 (q66.run (q72.run i))).copies) × Rack.Col (q42 (q66.run (q72.run i))) → Grid (Job.d (q44 (q66.run (q72.run i))))) (@Transfer.Prog.models_empty q72.stage) q92 :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q35 _ (fun i => Rack.Pod (q42 (q66.run (q72.run i))) (q44 (q66.run (q72.run i)))) q93 (@Transfer.Prog.rep_readType _ _ _ _ _ q76) :);
        have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q94 :); have q98 := (@Transfer.Prog.fits q72.stage
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) × Rack.Pod ρ.1.1.2 ρ.1.2) (fun ρ => Rack.Cell ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
        Rack.packCell ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) q35 q97 (observe a))
        (Cell E) (fun i => ⟨⟨⟨⟨PUnit.unit, q42 (q66.run (q72.run i))⟩, q44 (q66.run (q72.run i))⟩, q67 (q72.run i)⟩, q73 i⟩) q78 q95 :); (Transfer.doneBase q72.stage _ q98 :) :); (Transfer.discharge _ _ q35 _ _ q71 q99 :) :);
        (Transfer.discharge _ _ q31 _ _ q65 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type (Job E)) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Rack) q103 :)
      have q175 := fun (q132 : ShelfModel.Stage) => have q142 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q132) (@Transfer.tr_std q132 Type Bool) :); have q173 := (fun
        (q133 : ShelfModel.Sample → Rack) (q134 : Rep q132 rack q133) => have q137 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q133 (@Transfer.Prog.models_empty q132) q134 :);
        have q138 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q133 i).levels) (@Transfer.Prog.models_empty q132) q138 :);
        have q140 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Level _ (fun i => Fin (q133 i).levels) (@Transfer.Prog.models_empty q132) q140 :);
        have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q133 i).copies) q142 (@Transfer.Prog.rep_readType q132 _ _ _ _ (@Transfer.Prog.models_push q132 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q132) (@Transfer.Prog.rep_read q132 _ _ _ _ _ copyCount._proof_1 _ q137))) :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q143 :); have q145 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ q18 _ (fun i => Bool × Fin (q133 i).copies) q141 q144 :); have q146 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _
        (fun i => Fin (q133 i).levels × Bool × Fin (q133 i).copies) (@Transfer.Prog.models_empty q132) q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q133 i)) q147
        (@Transfer.Prog.rep_readType q132 _ _ _ _ q137) :); have q149 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _ (fun i => (Fin
        (q133 i).levels × Bool × Fin (q133 i).copies) × Rack.Col (q133 i)) (@Transfer.Prog.models_empty q132) q149 :); have q171 := (fun (q135 : ShelfModel.Sample → Job E) (q136 : Rep q132 q8 q135) =>
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ q135 (@Transfer.Prog.models_empty q132) q136 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q151 :);
        have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q135 i)) (@Transfer.Prog.models_empty q132) q152 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q153 :);
        have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => Grid (Job.d (q135 i))) q150 q154 :); have q156 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q155 :);
        have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q31 _ (fun i => (Fin (q133 i).levels × Bool × Fin (q133 i).copies) × Rack.Col (q133 i) → Grid (Job.d (q135 i))) (@Transfer.Prog.models_empty q132) q156 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ q135 q137 q136 :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q158 :); have q160 := (@Transfer.Prog.models_push q132
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty q31) q35 (fun i => ⟨PUnit.unit, (Fin (q133 i).levels × Bool × Fin (q133 i).copies) × Rack.Col (q133 i) → Grid (Job.d
        (q135 i))⟩) (fun i => Rack.Pod (q133 i) (q135 i)) q157 q159 :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q160 :); have q170 := (fun (q162 : Reidx q132) (q163 : (i : ShelfModel.Sample) → ((Fin (q133
        (q162.run i)).levels × Bool × Fin (q133 (q162.run i)).copies) × Rack.Col (q133 (q162.run i)) → Grid (Job.d (q135 (q162.run i)))) × Rack.Pod (q133 (q162.run i)) (q135 (q162.run i))) (q164 : Rep q162.stage a q163) =>
        have q165 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ (fun i => q133 (q162.run i)) (@Transfer.Prog.models_empty q162.stage) (Rep.reidx q134 q162) :); have q166 := (Transfer.Prog.models_push _ (fun ρ =>
        Job E) q7 _ q8 _ (fun i => q135 (q162.run i)) q165 (Rep.reidx q136 q162) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid
        (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (Cell E) _ a _ q163 q166 q164 :); have q168 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q166 :); have q169 := (@Transfer.Prog.fits q162.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) (fun ρ => Rack.observe ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) × Rack.Pod ρ.1.2 ρ.2) (Cell E) q96 a) q35 (fun i => ⟨⟨⟨PUnit.unit, q133 (q162.run i)⟩, q135
        (q162.run i)⟩, q163 i⟩) q167 q168 :); (Transfer.doneBase q162.stage _ q169 :) :); (Transfer.discharge _ _ (Cell E) _ _ q161 q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132 Type (Job E)) q171 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q132 Type Rack) q173 :)
      have q189 := fun (q1 : ShelfModel.Stage) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q187 := (fun
        (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Rack) q4 _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ levelCount._proof_1 _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 i).levels) (@Transfer.Prog.models_empty q1) q10 :);
        have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) q12 :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q2 i).copies) q15 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q9))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q18 _ (fun i =>
        Bool × Fin (q2 i).copies) q14 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q2 i).levels × Bool × Fin
        (q2 i).copies) (@Transfer.Prog.models_empty q1) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q2 i)) q21 (@Transfer.Prog.rep_readType q1 _ _ _ _ q9) :);
        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i))
        (@Transfer.Prog.models_empty q1) q23 :); have q185 := (fun (q5 : ShelfModel.Sample → Job E) (q6 : Rep q1 q8 q5) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => Job.d (q5 i)) (@Transfer.Prog.models_empty q1) q26 :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => Grid (Job.d (q5 i))) q24 q28 :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q31 _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i) → Grid
        (Job.d (q5 i))) (@Transfer.Prog.models_empty q1) q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ q5 q9 q6 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q33 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q35 _ (fun i => Rack.Pod (q2 i) (q5 i)) q32 q34 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q184 := (fun (q38 : Reidx q1)
        (q39 : (i : ShelfModel.Sample) → ((Fin (q2 (q38.run i)).levels × Bool × Fin (q2 (q38.run i)).copies) × Rack.Col (q2 (q38.run i)) → Grid (Job.d (q5 (q38.run i)))) × Rack.Pod (q2 (q38.run i)) (q5 (q38.run i)))
        (q40 : Rep q38.stage a q39) => have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ levelCount _ (fun i => (q2 (q38.run i)).levels) (@Transfer.Prog.models_empty q38.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q38))) :);
        have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Level _ (fun i => Fin (q2 (q38.run i)).levels)
        (@Transfer.Prog.models_empty q38.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage Type Bool) :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ copyCount _ (fun i => (q2 (q38.run i)).copies) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q38))) :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q2 (q38.run i)).copies) q109 q111 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q112 :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q18 _ (fun i => Bool × Fin (q2 (q38.run i)).copies) q108 q113 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q2 (q38.run i)).levels × Bool × Fin (q2 (q38.run i)).copies) (@Transfer.Prog.models_empty q38.stage) q115 :);
        have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q2 (q38.run i))) q116 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q38))) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _
        (fun i => (Fin (q2 (q38.run i)).levels × Bool × Fin (q2 (q38.run i)).copies) × Rack.Col (q2 (q38.run i))) (@Transfer.Prog.models_empty q38.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (masterN E) _ (fun i => Job.d (q5 (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _
        (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx q1 q7 _ q8 q5 q6 q38))) :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Grid ρ.2) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _
        (fun i => Grid (Job.d (q5 (q38.run i)))) q119 q121 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q31 _ (fun i => (Fin (q2
        (q38.run i)).levels × Bool × Fin (q2 (q38.run i)).copies) × Rack.Col (q2 (q38.run i)) → Grid (Job.d (q5 (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
        Rack) q4 _ rack _ (fun i => q2 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q3 q38) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Job E) q7 _ q8 _ (fun i => q5 (q38.run i)) q125 (Rep.reidx q6 q38) :);
        have q127 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ q35 _ (fun i => Rack.Pod (q2 (q38.run i)) (q5 (q38.run i))) q124 q127 :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj q31 q35) _ a _ q39 q128 q40 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q31 q35 a) _ q129 :);
        have q131 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Rack) × Job E) (fun ρ => (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2)) q31 q96 (ifst a) (fun i => ⟨⟨PUnit.unit, q2
        (q38.run i)⟩, q5 (q38.run i)⟩) (fun i => (q39 i).1) q126 q130 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q175) _ (@Transfer.Prog.models_push _ _ _ _ q96 a _ q39 q126 q40) :);
        have q177 := (@Transfer.Prog.models_push q38.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × Job E) × ((Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → Grid (Job.d ρ.2))) (fun ρ => Rack.Pod ρ.1.1.2 ρ.1.2) q35 q97
        (observe a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q38.run i)⟩, q5 (q38.run i)⟩, (q39 i).1⟩) (fun i => Rack.observe (q39 i)) q131 q176 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q105) _ q177 :);
        have q179 := (Transfer.tr_eq _ _ (packCell (ifst a) (observe a)) _ _ _ q178 q40 :); have q182 := (fun (q180 : ShelfModel.Sample) => q0 (q2 (q38.run q180)) (q5 (q38.run q180)) (q39 q180) :); (Transfer.doneBase q38.stage _
        (Transfer.finish _ _ q179 q182) :) :); (Transfer.discharge _ _ (Cell E) _ _ q37 q184 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (Job E)) q185 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q187 :)
      exact Transfer.doneClose _ _ q189); clear a; intro capture capture a); exact Rack.packCell_observe ..

-- In scope here for Cell and other products.
universe u v
scoped instance {A : Obj.{u}} {B : Obj.{v}} [a : Nonempty A] [b : Nonempty B] :
    Nonempty (A ×ᵢ B) := by (suffices q0 : ∀ {A : Type u} [a : Nonempty A] {B : Type v} [b : Nonempty B], Nonempty (A × B) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → Type u) (q3 : Rep q1 A q2) => have q20 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2
                                  (q4.run i))) => have q6 := (@Transfer.tr_std q4.stage (Type (v + 1)) (Type v) :); have q19 := (fun (q7 : ShelfModel.Sample → Type v) (q8 : Rep q4.stage B q7) => have q17 := (fun (q9 : Reidx q4.stage)
                                  (q10 : ∀ (i : ShelfModel.Sample), Nonempty (q7 (q9.run i))) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ (fun i => q2 (q4.run (q9.run i)))
                                  (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q4) q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _ (fun i => q7 (q9.run i)) q11
                                  (Rep.reidx q8 q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q15 := (fun (q14 : ShelfModel.Sample) => @q0 _ (q5 (q9.run q14)) _ (q10 q14) :);
                                  have q16 := (Transfer.finish _ _ (Transfer.tr_nonempty (ProdObj A B) _ q13) q15 :); (Transfer.doneBase q9.stage _ q16 :) :); (Transfer.dischargeProof _ _ _ b _ (Transfer.tr_nonempty _ _ q8) q17 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ q6 q19 :) :); (Transfer.dischargeProof _ _ _ a _ (Transfer.tr_nonempty _ _ q3) q20 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u + 1)) (Type u)) q22 :)
                                exact Transfer.doneClose _ _ q24); clear A B a b; intro A a B b); infer_instance
scoped instance {A : Obj.{u}} {B : Obj.{v}} [b : Nonempty B] :
    Nonempty (A ⟶ᵢ B) := by (suffices q0 : ∀ {B : Type v} [b : Nonempty B] {A : Type u}, Nonempty (A → B) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type v) (q3 : Rep q1 B q2) => have q16 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2
                                  (q4.run i))) => have q6 := (@Transfer.tr_std q4.stage (Type (u + 1)) (Type u) :); have q15 := (fun (q7 : ShelfModel.Sample → Type u) (q8 : Rep q4.stage A q7) => have q9 := (Transfer.Prog.models_push _
                                  (fun ρ => Type u) (GermKit.U.standard (Type u)) _ A _ q7 (@Transfer.Prog.models_empty q4.stage) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type v) (GermKit.U.standard (Type v)) _ B _
                                  (fun i => q2 (q4.run i)) q9 (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => @q0 _ (q5 q12) (q7 q12) :);
                                  have q14 := (Transfer.finish _ _ (Transfer.tr_nonempty (Arr A B) _ q11) q13 :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ q6 q15 :) :); (Transfer.dischargeProof _ _ _ b _
                                  (Transfer.tr_nonempty _ _ q3) q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (v + 1)) (Type v)) q18 :)
                                exact Transfer.doneClose _ _ q20); clear A B b; intro B b A); infer_instance

example : Nonempty (Cell E) := inferInstance

end OAI.NumberTheory.RankCircuits.Igneous
