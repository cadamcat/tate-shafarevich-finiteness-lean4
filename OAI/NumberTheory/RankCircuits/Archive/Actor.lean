-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
-- OAI.NumberTheory.EllipticRank: sparse cardinal estimate.
public import OAI.NumberTheory.RankCircuits.Marker.Move
public import OAI.NumberTheory.RankCircuits.Ramp.Size

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

/-- Bundle a shell permutation with a packet of inner permutations
indexed by source shell. -/
def ensemble {I A : Type*} (p : Equiv.Perm I) (f : I → Equiv.Perm A) :
    Equiv.Perm (I × A) where
  toFun x := (p x.1, f x.1 x.2)
  invFun x := (p⁻¹ x.1, (f (p⁻¹ x.1))⁻¹ x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

namespace Rack

variable {E : EC.Env} {r : Rack} {u : EC.Job E}

abbrev Actor (r : Rack) (u : EC.Job E) := r.Tile × r.Cell u
abbrev Stroke (r : Rack) (u : EC.Job E) := r.Tile → r.Registry u

/-- Translation on registers over tiles. -/
def actorShift (x : r.Stroke u) : Equiv.Perm (r.Actor u) :=
  ensemble 1 (fun b => cellShift (x b))

theorem actorShift_apply (x : r.Stroke u) (a : r.Actor u) :
    actorShift x a = (a.1, x a.1 + a.2.1, a.2.2) := rfl

theorem actorShift_zero : actorShift (0 : r.Stroke u) = 1 := by
  apply Equiv.ext; intro a; simp [actorShift_apply]

theorem actorShift_add (x y : r.Stroke u) :
    actorShift (x+y) = actorShift x * actorShift y := by
  apply Equiv.ext; intro a; simp [actorShift_apply,add_assoc]

/-- Apply a marker change. -/
def moveActor (u : EC.Job E) (s : r.Move) : Equiv.Perm (r.Actor u) :=
  ensemble s.perm (fun b => paintCell u (s.paint b))

theorem moveActor_apply (s : r.Move) (a : r.Actor u) :
    moveActor u s a = (s.perm a.1, paintCell u (s.paint a.1) a.2) := rfl

theorem moveActor_one (u : EC.Job E) :
    moveActor u (1 : r.Move) = 1 := by
  apply Equiv.ext
  intro a
  rw [moveActor_apply,PaintedPerm.paint_one,paintCell_one]
  rfl

theorem moveActor_mul (u : EC.Job E) (s t : r.Move) :
    moveActor u (s*t) = moveActor u s * moveActor u t := by
  apply Equiv.ext
  intro a
  rw [moveActor_apply, PaintedPerm.paint_mul, paintCell_mul]
  rfl

/-- Pull back a shift across a marker change. -/
def moveStroke (s : r.Move) (x : r.Stroke u) : r.Stroke u :=
  fun b => tug (s.paint b) (x (s.perm b))

theorem moveActor_shift (s : r.Move) (x : r.Stroke u) :
    moveActor u s * actorShift (moveStroke s x) = actorShift x * moveActor u s := by
  apply Equiv.ext; intro a
  exact Prod.ext rfl (paintCell_shift (s.paint a.1) (x (s.perm a.1)) a.2)

end Rack

variable {E : EC.Env}

/-- Acting lanes. -/
abbrev Actor (E : EC.Env) := Tile ×ᵢ Cell E

abbrev Stroke (E : EC.Env) := Tile ⟶ᵢ Registry E

def actorShift (x : Stroke E) : HPerm (Actor E) := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × (Fin (Rack.tileCount (delta% (delta% ρ.1).2)) → (Fin (delta% (delta% ρ.1).2).levels × Bool × Fin
  (delta% (delta% ρ.1).2).copies) × Rack.Col (delta% (delta% ρ.1).2) → EC.Grid (EC.Job.d (delta% ρ.2)))) (fun ρ => Equiv.Perm (Rack.Actor (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (fun ρ => Rack.actorShift (delta% ρ.2))
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (Rack.tileCount (delta% (delta% ρ.1).2)) → (Fin (delta% (delta% ρ.1).2).levels × Bool × Fin (delta% (delta% ρ.1).2).copies) × Rack.Col
  (delta% (delta% ρ.1).2) → EC.Grid (EC.Job.d (delta% ρ.2))) (Stroke E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack)
  (job E)) x) (HPerm (Actor E)) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        let q10 := GermKit.U.standard Type
                                                        have q67 := fun (q1 : ShelfModel.Stage) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1)
                                                          (@Transfer.tr_std q1 Type Bool) :); have q65 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                          (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q6 :); have q8 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 i)) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :);
                                                          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Tile _ (fun i => Fin (Rack.tileCount (q2 i))) (@Transfer.Prog.models_empty q1) q9 :);
                                                          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ levelCount._proof_1 _ q6))) :);
                                                          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Copy _ (fun i => Fin (q2 i).copies) q13 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q6))) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 i).copies) q12 q15 :);
                                                          have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin
                                                          (q2 i).levels × Bool × Fin (q2 i).copies) (@Transfer.Prog.models_empty q1) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Col _ (fun i => Rack.Col (q2 i)) q18
                                                          (@Transfer.Prog.rep_readType q1 _ _ _ _ q6) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                                                          Type) q10 _ Axis _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) q20 :); have q63 := (fun
                                                          (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q22 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4
                                                          (@Transfer.Prog.models_empty q1) q5 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                          (masterN E) _ (fun i => EC.Job.d (q4 i)) (@Transfer.Prog.models_empty q1) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q24 :);
                                                          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q4 i))) q21 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Registry E) _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col
                                                          (q2 i) → EC.Grid (EC.Job.d (q4 i))) q11 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q62 := (fun (q30 : Reidx q1)
                                                          (q31 : (i : ShelfModel.Sample) → Fin (Rack.tileCount (q2 (q30.run i))) → (Fin (q2 (q30.run i)).levels × Bool × Fin (q2 (q30.run i)).copies) × Rack.Col (q2 (q30.run i)) → EC.Grid
                                                          (EC.Job.d (q4 (q30.run i)))) (q32 : Rep q30.stage x q31) => have q33 := (@Transfer.Prog.models_push q30.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin
                                                          (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid (EC.Job.d ρ.2)) (Stroke E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ =>
                                                          EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x (fun i => ⟨⟨PUnit.unit, q2 (q30.run i)⟩, q4
                                                          (q30.run i)⟩) q31 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q30))
                                                          (@Rep.reidx q1 _ _ _ q4 q5 q30)) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q30.run i))
                                                          (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q3 q30) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q34 :); have q36 := (Transfer.Prog.models_push _
                                                          (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 (q30.run i))) (@Transfer.Prog.models_empty q30.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Tile _ (fun i => Fin (Rack.tileCount (q2 (q30.run i))))
                                                          (@Transfer.Prog.models_empty q30.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Level _ (fun i => Fin (q2 (q30.run i)).levels)
                                                          (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q30.stage)
                                                          (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q34))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (fixed Bool) _ (fun i => Bool)
                                                          (@Transfer.Prog.models_empty q30.stage) (@Transfer.tr_std q30.stage Type Bool) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Copy _ (fun i => Fin (q2
                                                          (q30.run i)).copies) q40 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q30.stage)
                                                          (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q34))) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :);
                                                          have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 (q30.run i)).copies) q39 q42 :);
                                                          have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Row _ (fun i => Fin (q2
                                                          (q30.run i)).levels × Bool × Fin (q2 (q30.run i)).copies) (@Transfer.Prog.models_empty q30.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Col _
                                                          (fun i => Rack.Col (q2 (q30.run i))) q45 (@Transfer.Prog.rep_readType _ _ _ _ _ q34) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :);
                                                          have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ Axis _ (fun i => (Fin (q2 (q30.run i)).levels × Bool × Fin (q2 (q30.run i)).copies) × Rack.Col (q2 (q30.run i)))
                                                          (@Transfer.Prog.models_empty q30.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q4 (q30.run i)))
                                                          (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                          (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx q1 _ _ _ q4 q5 q30))) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q49 :);
                                                          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q4 (q30.run i)))) q48 q50 :); have q52 := (Transfer.Prog.rep_readType _
                                                          (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _ (Registry E) _ (fun i => (Fin (q2 (q30.run i)).levels × Bool × Fin (q2
                                                          (q30.run i)).copies) × Rack.Col (q2 (q30.run i)) → EC.Grid (EC.Job.d (q4 (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q52 :); have q54 := (Transfer.Prog.models_push _
                                                          (fun ρ => Type) q10 _ (Pod E) _ (fun i => Rack.Pod (q2 (q30.run i)) (q4 (q30.run i))) q53 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q34
                                                          (@Rep.reidx q1 _ _ _ q4 q5 q30))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _
                                                          (Cell E) _ (fun i => ((Fin (q2 (q30.run i)).levels × Bool × Fin (q2 (q30.run i)).copies) × Rack.Col (q2 (q30.run i)) → EC.Grid (EC.Job.d (q4 (q30.run i)))) × Rack.Pod (q2
                                                          (q30.run i)) (q4 (q30.run i))) q38 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _
                                                          (Actor E) _ (fun i => Fin (Rack.tileCount (q2 (q30.run i))) × ((Fin (q2 (q30.run i)).levels × Bool × Fin (q2 (q30.run i)).copies) × Rack.Col (q2 (q30.run i)) → EC.Grid (EC.Job.d (q4
                                                          (q30.run i)))) × Rack.Pod (q2 (q30.run i)) (q4 (q30.run i))) (@Transfer.Prog.models_empty q30.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q10 _
                                                          (Actor E) _ (fun i => Fin (Rack.tileCount (q2 (q30.run i))) × ((Fin (q2 (q30.run i)).levels × Bool × Fin (q2 (q30.run i)).copies) × Rack.Col (q2 (q30.run i)) → EC.Grid (EC.Job.d (q4
                                                          (q30.run i)))) × Rack.Pod (q2 (q30.run i)) (q4 (q30.run i))) q58 q57 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q59 :);
                                                          have q61 := (@Transfer.Prog.fits q30.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × (Fin
                                                          (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid (EC.Job.d ρ.2))) (fun ρ => Equiv.Perm (Rack.Actor ρ.1.1.2 ρ.1.2)) (fun ρ =>
                                                          Rack.actorShift ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin
                                                          (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid (EC.Job.d ρ.2)) (Stroke E) (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ =>
                                                          EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) x) (HPerm (Actor E)) (fun i => ⟨⟨⟨PUnit.unit, q2
                                                          (q30.run i)⟩, q4 (q30.run i)⟩, q31 i⟩) q33 q60 :); (Transfer.doneBase q30.stage _ q61 :) :); (Transfer.discharge _ _ (Stroke E) _ _ q29 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                          (@Transfer.tr_std q1 Type (EC.Job E)) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q65 :)
                                                        exact Transfer.doneClose _ _ q67))

def moveActor (E : EC.Env) (s : Move) : HPerm (Actor E) :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move (delta% (delta% ρ.1).2)) (fun ρ => Equiv.Perm (Rack.Actor (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (fun ρ => Rack.moveActor
    (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move (delta% (delta% ρ.1).2)) Move (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) s) (HPerm (Actor E)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q14 := GermKit.U.standard Type
       have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → EC.Job E) (q3 : Rep q1 (job E) q2) => have q44 := (fun (q4 : ShelfModel.Sample → Rack) (q5 : Rep q1 rack q4) => have q41 := (fun (q6 : Reidx q1)
         (q7 : (i : ShelfModel.Sample) → Rack.Move (q4 (q6.run i))) (q8 : Rep q6.stage s q7) => have q9 := (@Transfer.Prog.models_push q6.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move (Transfer.Prog.push
         ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) s (fun i => ⟨⟨PUnit.unit, q4 (q6.run i)⟩, q2 (q6.run i)⟩) q7
         (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q4 q5 q6)) (@Rep.reidx q1 _ _ _ q2 q3 q6)) q8 :);
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q4 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :);
         have q11 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q4 (q6.run i)))
         (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Tile _ (fun i => Fin (Rack.tileCount (q4
         (q6.run i)))) (@Transfer.Prog.models_empty q6.stage) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q4 (q6.run i)).levels) (@Transfer.Prog.models_empty q6.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q10))) :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage Type Bool) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q14 _ Copy _ (fun i => Fin (q4 (q6.run i)).copies) q17 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage)
         (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q10))) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (ProdObj
         (fixed Bool) Copy) _ (fun i => Bool × Fin (q4 (q6.run i)).copies) q16 q19 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _
         (fun i => Fin (q4 (q6.run i)).levels × Bool × Fin (q4 (q6.run i)).copies) (@Transfer.Prog.models_empty q6.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q4 (q6.run i))) q22
         (@Transfer.Prog.rep_readType _ _ _ _ _ q10) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin (q4
         (q6.run i)).levels × Bool × Fin (q4 (q6.run i)).copies) × Rack.Col (q4 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _
         (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
         (masterN E) _ (fun i => EC.Job.d (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q14 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q2 (q6.run i)))) q25 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _
         (Registry E) _ (fun i => (Fin (q4 (q6.run i)).levels × Bool × Fin (q4 (q6.run i)).copies) × Rack.Col (q4 (q6.run i)) → EC.Grid (EC.Job.d (q2 (q6.run i)))) (@Transfer.Prog.models_empty q6.stage) q31 :);
         have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Pod E) _ (fun i => Rack.Pod (q4 (q6.run i)) (q2 (q6.run i))) q32 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q10
         (Rep.reidx q3 q6))) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Cell E) _ (fun i => ((Fin (q4 (q6.run i)).levels × Bool × Fin (q4
         (q6.run i)).copies) × Rack.Col (q4 (q6.run i)) → EC.Grid (EC.Job.d (q2 (q6.run i)))) × Rack.Pod (q4 (q6.run i)) (q2 (q6.run i))) q15 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :);
         have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Actor E) _ (fun i => Fin (Rack.tileCount (q4 (q6.run i))) × ((Fin (q4 (q6.run i)).levels × Bool × Fin (q4 (q6.run i)).copies) × Rack.Col (q4 (q6.run i)) → EC.Grid
         (EC.Job.d (q2 (q6.run i)))) × Rack.Pod (q4 (q6.run i)) (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Actor E) _ (fun i => Fin (Rack.tileCount (q4
         (q6.run i))) × ((Fin (q4 (q6.run i)).levels × Bool × Fin (q4 (q6.run i)).copies) × Rack.Col (q4 (q6.run i)) → EC.Grid (EC.Job.d (q2 (q6.run i)))) × Rack.Pod (q4 (q6.run i)) (q2 (q6.run i))) q37 q36 :);
         have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q38 :); have q40 := (@Transfer.Prog.fits q6.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Equiv.Perm
         (Rack.Actor ρ.1.1.2 ρ.1.2)) (fun ρ => Rack.moveActor ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed
         (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) s) (HPerm (Actor E)) (fun i => ⟨⟨⟨PUnit.unit, q4 (q6.run i)⟩, q2 (q6.run i)⟩, q7 i⟩) q9 q39 :);
         (Transfer.doneBase q6.stage _ q40 :) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Rack.Move ρ.2) _ _ q42 :); (Transfer.discharge _ _ Move _ _ q43 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q44 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q46 :)
       exact Transfer.doneClose _ _ q48))

def moveStroke (s : Move) (x : Stroke E) : Stroke E :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move (delta% (delta% ρ.1).2)) × (Fin (Rack.tileCount (delta% (delta% (delta% ρ.1).1).2)) → (Fin (delta% (delta% (delta% ρ.1).1).2).levels × Bool × Fin
    (delta% (delta% (delta% ρ.1).1).2).copies) × Rack.Col (delta% (delta% (delta% ρ.1).1).2) → EC.Grid (EC.Job.d (delta% (delta% ρ.1).2)))) (fun ρ => Rack.Stroke (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Rack.moveStroke (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move (delta% (delta% ρ.1).2)) (fun ρ => Fin (Rack.tileCount
    (delta% (delta% (delta% ρ.1).1).2)) → (Fin (delta% (delta% (delta% ρ.1).1).2).levels × Bool × Fin (delta% (delta% (delta% ρ.1).1).2).copies) × Rack.Col (delta% (delta% (delta% ρ.1).1).2) → EC.Grid (EC.Job.d (delta% (delta% ρ.1).2)))
    (Stroke E) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move (delta% (delta% ρ.1).2)) Move (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)) s) x) (Stroke E) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q13 := GermKit.U.standard Type
       let q36 := Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)
       have q69 := fun (q1 : ShelfModel.Stage) => have q67 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q64 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Rack.Move (q2 (q4.run i)))
         (q6 : Rep q4.stage s q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q10 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 (q4.run i)))
         (@Transfer.Prog.models_empty q4.stage) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Tile _ (fun i => Fin (Rack.tileCount (q2
         (q4.run i)))) (@Transfer.Prog.models_empty q4.stage) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Level _ (fun i => Fin (q2 (q4.run i)).levels) (@Transfer.Prog.models_empty q4.stage)
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q9))) :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type Bool) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q13 _ Copy _ (fun i => Fin (q2 (q4.run i)).copies) q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage)
         (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q9))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (ProdObj
         (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 (q4.run i)).copies) q15 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _
         (fun i => Fin (q2 (q4.run i)).levels × Bool × Fin (q2 (q4.run i)).copies) (@Transfer.Prog.models_empty q4.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q2 (q4.run i))) q21
         (@Transfer.Prog.rep_readType _ _ _ _ _ q9) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _ (fun i => (Fin (q2
         (q4.run i)).levels × Bool × Fin (q2 (q4.run i)).copies) × Rack.Col (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q23 :); have q62 := (fun (q7 : ShelfModel.Sample → EC.Job E) (q8 : Rep q4.stage (job E) q7) =>
         have q25 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q7 (@Transfer.Prog.models_empty q4.stage) q8 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q25 :);
         have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q7 i)) (@Transfer.Prog.models_empty q4.stage) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q27 :);
         have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q7 i))) q24 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :);
         have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Registry E) _ (fun i => (Fin (q2 (q4.run i)).levels × Bool × Fin (q2 (q4.run i)).copies) × Rack.Col (q2 (q4.run i)) → EC.Grid (EC.Job.d (q7 i))) q14 q30 :);
         have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q61 := (fun (q33 : Reidx q4.stage) (q34 : (i : ShelfModel.Sample) → Fin (Rack.tileCount (q2 (q4.run (q33.run i)))) → (Fin (q2 (q4.run
         (q33.run i))).levels × Bool × Fin (q2 (q4.run (q33.run i))).copies) × Rack.Col (q2 (q4.run (q33.run i))) → EC.Grid (EC.Job.d (q7 (q33.run i)))) (q35 : Rep q33.stage x q34) => have q37 := (@Transfer.Prog.models_push q33.stage
         ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q36 s (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q33.run i))⟩, q7 (q33.run i)⟩) (fun i => q5 (q33.run i)) (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q4) q33)) (@Rep.reidx _ _ _ _ q7 q8 q33)) (Rep.reidx q6 q33) :);
         have q38 := (@Transfer.Prog.models_push q33.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Fin
         (Rack.tileCount ρ.1.1.2) → (Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) × Rack.Col ρ.1.1.2 → EC.Grid (EC.Job.d ρ.1.2)) (Stroke E) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ =>
         Rack.Move ρ.1.2) Move q36 s) x (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q33.run i))⟩, q7 (q33.run i)⟩, q5 (q33.run i)⟩) q34 q37 q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q4.run
         (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q3 q4) q33) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 (q4.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q41 :);
         have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Tile _ (fun i => Fin (Rack.tileCount (q2 (q4.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q13 _ Level _ (fun i => Fin (q2 (q4.run (q33.run i))).levels) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
         (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q39))) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (fixed Bool) _ (fun i => Bool)
         (@Transfer.Prog.models_empty q33.stage) (@Transfer.tr_std q33.stage Type Bool) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Copy _ (fun i => Fin (q2 (q4.run (q33.run i))).copies) q45
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q39))) :);
         have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 (q4.run
         (q33.run i))).copies) q44 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Row _ (fun i => Fin (q2 (q4.run
         (q33.run i))).levels × Bool × Fin (q2 (q4.run (q33.run i))).copies) (@Transfer.Prog.models_empty q33.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Col _ (fun i => Rack.Col (q2 (q4.run
         (q33.run i)))) q50 (@Transfer.Prog.rep_readType _ _ _ _ _ q39) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Axis _ (fun i => (Fin
         (q2 (q4.run (q33.run i))).levels × Bool × Fin (q2 (q4.run (q33.run i))).copies) × Rack.Col (q2 (q4.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
         (masterN E) _ (fun i => EC.Job.d (q7 (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
         (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ q7 q8 q33))) :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (GridM E) _
         (fun i => EC.Grid (EC.Job.d (q7 (q33.run i)))) q53 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ (Registry E) _ (fun i => (Fin
         (q2 (q4.run (q33.run i))).levels × Bool × Fin (q2 (q4.run (q33.run i))).copies) × Rack.Col (q2 (q4.run (q33.run i))) → EC.Grid (EC.Job.d (q7 (q33.run i)))) q43 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q58 :); have q60 := (@Transfer.Prog.fits q33.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) × (Fin
         (Rack.tileCount ρ.1.1.2) → (Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) × Rack.Col ρ.1.1.2 → EC.Grid (EC.Job.d ρ.1.2))) (fun ρ => Rack.Stroke ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Rack.moveStroke ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Fin (Rack.tileCount ρ.1.1.2) → (Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) × Rack.Col ρ.1.1.2 → EC.Grid (EC.Job.d ρ.1.2)) (Stroke E)
         (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q36 s) x) (Stroke E) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q33.run i))⟩, q7 (q33.run i)⟩, q5 (q33.run i)⟩, q34 i⟩) q38 q59 :);
         (Transfer.doneBase q33.stage _ q60 :) :); (Transfer.discharge _ _ (Stroke E) _ _ q32 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type (EC.Job E)) q62 :) :); have q65 := (Transfer.Prog.models_push _
         (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Move ρ.2) _ _ q65 :); (Transfer.discharge _ _ Move _ _ q66 q64 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q67 :)
       exact Transfer.doneClose _ _ q69))

theorem moveActor_one (E : EC.Env) : moveActor E 1 = 1 := by
  (suffices q0 : ∀ (capture : Rack), ∀ (x3 : EC.Job E), @Eq (Fin (Rack.tileCount capture) × ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → EC.Grid (EC.Job.d x3)) × Rack.Pod capture x3 ≃ Fin
     (Rack.tileCount capture) × ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → EC.Grid (EC.Job.d x3)) × Rack.Pod capture x3) (Rack.moveActor x3 1) (Equiv.refl (Fin
     (Rack.tileCount capture) × ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → EC.Grid (EC.Job.d x3)) × Rack.Pod capture x3)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q14 := Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)
      let q20 := GermKit.U.standard Type
      have q54 := fun (q6 : ShelfModel.Stage) => have q52 := (fun (q7 : ShelfModel.Sample → EC.Job E) (q8 : Rep q6 (job E) q7) => have q50 := (fun (q9 : ShelfModel.Sample → Rack) (q10 : Rep q6 rack q9) => have q47 := (fun (q11 : Reidx q6)
        (q12 : (i : ShelfModel.Sample) → Rack.Move (q9 (q11.run i))) (q13 : @Rep q11.stage Move (fun i => Rack.Move (q9 (q11.run i))) 1 q12) => have q15 := (@Transfer.Prog.models_push q11.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E)
        (fun ρ => Rack.Move ρ.1.2) Move q14 1 (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q7 (q11.run i)⟩) q12 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q6 _ _ _ q9 q10 q11)) (@Rep.reidx q6 _ _ _ q7 q8 q11)) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage)
        (Rep.reidx q10 q11) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q9 (q11.run i)))
        (@Transfer.Prog.models_empty q11.stage) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Tile _ (fun i => Fin (Rack.tileCount (q9
        (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Level _ (fun i => Fin (q9 (q11.run i)).levels) (@Transfer.Prog.models_empty q11.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q16))) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q11.stage) (@Transfer.tr_std q11.stage Type Bool) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q20 _ Copy _ (fun i => Fin (q9 (q11.run i)).copies) q23 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q11.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q16))) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (ProdObj
        (fixed Bool) Copy) _ (fun i => Bool × Fin (q9 (q11.run i)).copies) q22 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Row _
        (fun i => Fin (q9 (q11.run i)).levels × Bool × Fin (q9 (q11.run i)).copies) (@Transfer.Prog.models_empty q11.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Col _ (fun i => Rack.Col (q9
        (q11.run i))) q28 (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Axis _ (fun i => (Fin (q9
        (q11.run i)).levels × Bool × Fin (q9 (q11.run i)).copies) × Rack.Col (q9 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _
        (fun i => q7 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q8 q11) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (masterN E) _ (fun i => EC.Job.d (q7 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q20 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q7 (q11.run i)))) q31 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _
        (Registry E) _ (fun i => (Fin (q9 (q11.run i)).levels × Bool × Fin (q9 (q11.run i)).copies) × Rack.Col (q9 (q11.run i)) → EC.Grid (EC.Job.d (q7 (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q37 :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Pod E) _ (fun i => Rack.Pod (q9 (q11.run i)) (q7 (q11.run i))) q38 (@Transfer.Prog.rep_readType _ _ _ q14 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q16
        (Rep.reidx q8 q11))) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Cell E) _ (fun i => ((Fin (q9 (q11.run i)).levels × Bool × Fin (q9
        (q11.run i)).copies) × Rack.Col (q9 (q11.run i)) → EC.Grid (EC.Job.d (q7 (q11.run i)))) × Rack.Pod (q9 (q11.run i)) (q7 (q11.run i))) q21 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Actor E) _ (fun i => Fin (Rack.tileCount (q9 (q11.run i))) × ((Fin (q9 (q11.run i)).levels × Bool × Fin (q9 (q11.run i)).copies) × Rack.Col (q9 (q11.run i)) → EC.Grid
        (EC.Job.d (q7 (q11.run i)))) × Rack.Pod (q9 (q11.run i)) (q7 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Actor E) _ (fun i => Fin (Rack.tileCount (q9
        (q11.run i))) × ((Fin (q9 (q11.run i)).levels × Bool × Fin (q9 (q11.run i)).copies) × Rack.Col (q9 (q11.run i)) → EC.Grid (EC.Job.d (q7 (q11.run i)))) × Rack.Pod (q9 (q11.run i)) (q7 (q11.run i))) q43 q42 :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q44 :); have q46 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Equiv.Perm
        (Rack.Actor ρ.1.1.2 ρ.1.2)) (fun ρ => Rack.moveActor ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q14 1) (HPerm (Actor E)) (fun i => ⟨⟨⟨PUnit.unit, q9 (q11.run i)⟩, q7
        (q11.run i)⟩, q12 i⟩) q15 q45 :); (Transfer.doneBase q11.stage _ q46 :) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q9 (@Transfer.Prog.models_empty q6) q10 :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Move ρ.2) _ _ q48 :); (Transfer.discharge _ _ Move _ _ q49 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Rack) q50 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type (EC.Job E)) q52 :)
      have q92 := fun (q1 : ShelfModel.Stage) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q90 := (fun
        (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q57 := (Transfer.Prog.rep_read _ _ _ _ _ instOneElMove._proof_1 _ q55 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Tile _ (fun i => Fin (Rack.tileCount (q2 i))) (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ tileCount._proof_1 _ q55))) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Level _ (fun i => Fin (q2 i).levels) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ levelCount._proof_1 _ q55))) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Copy _ (fun i => Fin (q2 i).copies) q62
        (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_read q1 _ _ _ _ _ copyCount._proof_1 _ q55))) :);
        have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (ProdObj (fixed Bool) Copy) _ (fun i => Bool × Fin (q2 i).copies) q61 q64 :);
        have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Row _ (fun i => Fin (q2 i).levels × Bool × Fin (q2 i).copies)
        (@Transfer.Prog.models_empty q1) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Col _ (fun i => Rack.Col (q2 i)) q67 (@Transfer.Prog.rep_readType q1 _ _ _ _ q55) :); have q69 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ Axis _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i)) (@Transfer.Prog.models_empty q1) q69 :);
        have q88 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q56 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 q55 q5 :); have q58 := (@Transfer.Prog.models_push q1
        ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q14 1 (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) (fun i => 1) q56 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q58 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q71 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q4 i)) (@Transfer.Prog.models_empty q1) q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q73 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q4 i))) q70 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Registry E) _ (fun i => (Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i) → EC.Grid (EC.Job.d (q4 i))) (@Transfer.Prog.models_empty q1) q76 :);
        have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Pod ρ.1.2 ρ.2) _ _ q56 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Pod E) _ (fun i => Rack.Pod (q2 i) (q4 i)) q77 q78 :);
        have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Cell E) _ (fun i => ((Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col
        (q2 i) → EC.Grid (EC.Job.d (q4 i))) × Rack.Pod (q2 i) (q4 i)) q60 q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Actor E) _
        (fun i => Fin (Rack.tileCount (q2 i)) × ((Fin (q2 i).levels × Bool × Fin (q2 i).copies) × Rack.Col (q2 i) → EC.Grid (EC.Job.d (q4 i))) × Rack.Pod (q2 i) (q4 i)) (@Transfer.Prog.models_empty q1) q82 :);
        have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 (Actor E)) _ q83 :); have q86 := (fun (q85 : ShelfModel.Sample) => q0 (q2 q85) (q4 q85) :); have q87 := (Transfer.finish _ _ (Transfer.tr_eq _ _
        (moveActor E 1) _ _ _ q59 q84) q86 :); (Transfer.doneBase q1 _ q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type (EC.Job E)) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q90 :)
      exact Transfer.doneClose _ _ q92); intro capture capture); exact Rack.moveActor_one _

theorem moveActor_mul (E : EC.Env) (s t : Move) :
    moveActor E (s*t) = moveActor E s * moveActor E t := by
  (suffices q0 : ∀ (capture : Rack), ∀ (x5 : EC.Job E), ∀ (x6 : Rack.Move capture), ∀ (x7 : Rack.Move capture), @Eq (Fin (Rack.tileCount capture) × ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → EC.Grid
     (EC.Job.d x5)) × Rack.Pod capture x5 ≃ Fin (Rack.tileCount capture) × ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → EC.Grid (EC.Job.d x5)) × Rack.Pod capture x5) (Rack.moveActor x5 (x6 * x7)) (@Equiv.trans (Fin
     (Rack.tileCount capture) × ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → EC.Grid (EC.Job.d x5)) × Rack.Pod capture x5) (Fin
     (Rack.tileCount capture) × ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → EC.Grid (EC.Job.d x5)) × Rack.Pod capture x5) (Fin
     (Rack.tileCount capture) × ((Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → EC.Grid (EC.Job.d x5)) × Rack.Pod capture x5) (Rack.moveActor x5 x7) (Rack.moveActor x5 x6)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q20 := Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) (job E)
      let q26 := GermKit.U.standard Type
      let q32 := ProdObj (fixed Bool) Copy
      let q50 := Actor E
      have q62 := fun (q12 : ShelfModel.Stage) => have q60 := (fun (q13 : ShelfModel.Sample → EC.Job E) (q14 : Rep q12 (job E) q13) => have q58 := (fun (q15 : ShelfModel.Sample → Rack) (q16 : Rep q12 rack q15) => have q55 := (fun
        (q17 : Reidx q12) (q18 : (i : ShelfModel.Sample) → Rack.Move (q15 (q17.run i))) (q19 : Rep q17.stage (s * t) q18) => have q21 := (@Transfer.Prog.models_push q17.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ =>
        Rack.Move ρ.1.2) Move q20 (s * t) (fun i => ⟨⟨PUnit.unit, q15 (q17.run i)⟩, q13 (q17.run i)⟩) q18 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q12 _ _ _ q15 q16 q17)) (@Rep.reidx q12 _ _ _ q13 q14 q17)) q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q15 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx q16 q17) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q15 (q17.run i)))
        (@Transfer.Prog.models_empty q17.stage) q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Tile _ (fun i => Fin (Rack.tileCount (q15
        (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Level _ (fun i => Fin (q15 (q17.run i)).levels) (@Transfer.Prog.models_empty q17.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q22))) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q17.stage) (@Transfer.tr_std q17.stage Type Bool) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ Copy _ (fun i => Fin (q15 (q17.run i)).copies) q29 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q22))) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q32 _ (fun i =>
        Bool × Fin (q15 (q17.run i)).copies) q28 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Row _ (fun i => Fin (q15
        (q17.run i)).levels × Bool × Fin (q15 (q17.run i)).copies) (@Transfer.Prog.models_empty q17.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Col _ (fun i => Rack.Col (q15 (q17.run i))) q35
        (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Axis _ (fun i => (Fin (q15
        (q17.run i)).levels × Bool × Fin (q15 (q17.run i)).copies) × Rack.Col (q15 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _
        (fun i => q13 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q14 q17) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q13 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _
        (fun ρ => Type) q26 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q13 (q17.run i)))) q38 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ (Registry E) _ (fun i => (Fin (q15 (q17.run i)).levels × Bool × Fin (q15 (q17.run i)).copies) × Rack.Col (q15 (q17.run i)) → EC.Grid (EC.Job.d (q13 (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Pod E) _ (fun i => Rack.Pod (q15 (q17.run i)) (q13 (q17.run i))) q45 (@Transfer.Prog.rep_readType _ _ _ q20 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q22
        (Rep.reidx q14 q17))) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Cell E) _ (fun i => ((Fin (q15 (q17.run i)).levels × Bool × Fin
        (q15 (q17.run i)).copies) × Rack.Col (q15 (q17.run i)) → EC.Grid (EC.Job.d (q13 (q17.run i)))) × Rack.Pod (q15 (q17.run i)) (q13 (q17.run i))) q27 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q50 _ (fun i => Fin (Rack.tileCount (q15 (q17.run i))) × ((Fin (q15 (q17.run i)).levels × Bool × Fin (q15 (q17.run i)).copies) × Rack.Col (q15 (q17.run i)) → EC.Grid
        (EC.Job.d (q13 (q17.run i)))) × Rack.Pod (q15 (q17.run i)) (q13 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q50 _ (fun i => Fin (Rack.tileCount (q15
        (q17.run i))) × ((Fin (q15 (q17.run i)).levels × Bool × Fin (q15 (q17.run i)).copies) × Rack.Col (q15 (q17.run i)) → EC.Grid (EC.Job.d (q13 (q17.run i)))) × Rack.Pod (q15 (q17.run i)) (q13 (q17.run i))) q51 q49 :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q52 :); have q54 := (@Transfer.Prog.fits q17.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Equiv.Perm
        (Rack.Actor ρ.1.1.2 ρ.1.2)) (fun ρ => Rack.moveActor ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q20 (s * t)) (HPerm q50) (fun i => ⟨⟨⟨PUnit.unit, q15 (q17.run i)⟩, q13
        (q17.run i)⟩, q18 i⟩) q21 q53 :); (Transfer.doneBase q17.stage _ q54 :) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q15 (@Transfer.Prog.models_empty q12) q16 :);
        have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Move ρ.2) _ _ q56 :); (Transfer.discharge _ _ Move _ _ q57 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Rack) q58 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type (EC.Job E)) q60 :)
      have q69 := @hetrans._proof_1 q50 q50 q50 (moveActor E t) (moveActor E s)
      have q137 := fun (q93 : ShelfModel.Stage) => have q135 := (fun (q94 : ShelfModel.Sample → EC.Job E) (q95 : Rep q93 (job E) q94) => have q133 := (fun (q96 : ShelfModel.Sample → Rack) (q97 : Rep q93 rack q96) => have q130 := (fun
        (q98 : Reidx q93) (q99 : (i : ShelfModel.Sample) → Rack.Move (q96 (q98.run i))) (q100 : Rep q98.stage t q99) => have q101 := (@Transfer.Prog.models_push q98.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ =>
        Rack.Move ρ.1.2) Move q20 t (fun i => ⟨⟨PUnit.unit, q96 (q98.run i)⟩, q94 (q98.run i)⟩) q99 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q93 _ _ _ q96 q97 q98)) (@Rep.reidx q93 _ _ _ q94 q95 q98)) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q96 (q98.run i)) (@Transfer.Prog.models_empty q98.stage)
        (Rep.reidx q97 q98) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q96 (q98.run i)))
        (@Transfer.Prog.models_empty q98.stage) q103 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Tile _ (fun i => Fin (Rack.tileCount (q96
        (q98.run i)))) (@Transfer.Prog.models_empty q98.stage) q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Level _ (fun i => Fin (q96 (q98.run i)).levels) (@Transfer.Prog.models_empty q98.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q98.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q102))) :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q98.stage) (@Transfer.tr_std q98.stage Type Bool) :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ Copy _ (fun i => Fin (q96 (q98.run i)).copies) q108 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q98.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q102))) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q32 _ (fun i =>
        Bool × Fin (q96 (q98.run i)).copies) q107 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Row _ (fun i => Fin (q96
        (q98.run i)).levels × Bool × Fin (q96 (q98.run i)).copies) (@Transfer.Prog.models_empty q98.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Col _ (fun i => Rack.Col (q96 (q98.run i))) q113
        (@Transfer.Prog.rep_readType _ _ _ _ _ q102) :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Axis _ (fun i => (Fin (q96
        (q98.run i)).levels × Bool × Fin (q96 (q98.run i)).copies) × Rack.Col (q96 (q98.run i))) (@Transfer.Prog.models_empty q98.stage) q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i =>
        EC.Job.d (q94 (q98.run i))) (@Transfer.Prog.models_empty q98.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q98.stage)
        (@Rep.reidx q93 _ _ _ q94 q95 q98))) :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q94
        (q98.run i)))) q116 q118 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Registry E) _ (fun i => (Fin (q96
        (q98.run i)).levels × Bool × Fin (q96 (q98.run i)).copies) × Rack.Col (q96 (q98.run i)) → EC.Grid (EC.Job.d (q94 (q98.run i)))) (@Transfer.Prog.models_empty q98.stage) q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ (Pod E) _ (fun i => Rack.Pod (q96 (q98.run i)) (q94 (q98.run i))) q121 (@Transfer.Prog.rep_readType _ _ _ q20 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q102 (@Rep.reidx q93 _ _ _ q94 q95 q98))) :);
        have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Cell E) _ (fun i => ((Fin (q96 (q98.run i)).levels × Bool × Fin (q96
        (q98.run i)).copies) × Rack.Col (q96 (q98.run i)) → EC.Grid (EC.Job.d (q94 (q98.run i)))) × Rack.Pod (q96 (q98.run i)) (q94 (q98.run i))) q106 q123 :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q124 :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q50 _ (fun i => Fin (Rack.tileCount (q96 (q98.run i))) × ((Fin (q96 (q98.run i)).levels × Bool × Fin (q96 (q98.run i)).copies) × Rack.Col (q96 (q98.run i)) → EC.Grid
        (EC.Job.d (q94 (q98.run i)))) × Rack.Pod (q96 (q98.run i)) (q94 (q98.run i))) (@Transfer.Prog.models_empty q98.stage) q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q50 _ (fun i => Fin (Rack.tileCount (q96
        (q98.run i))) × ((Fin (q96 (q98.run i)).levels × Bool × Fin (q96 (q98.run i)).copies) × Rack.Col (q96 (q98.run i)) → EC.Grid (EC.Job.d (q94 (q98.run i)))) × Rack.Pod (q96 (q98.run i)) (q94 (q98.run i))) q126 q125 :);
        have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q127 :); have q129 := (@Transfer.Prog.fits q98.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Equiv.Perm
        (Rack.Actor ρ.1.1.2 ρ.1.2)) (fun ρ => Rack.moveActor ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q20 t) (HPerm q50) (fun i => ⟨⟨⟨PUnit.unit, q96 (q98.run i)⟩, q94
        (q98.run i)⟩, q99 i⟩) q101 q128 :); (Transfer.doneBase q98.stage _ q129 :) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q96 (@Transfer.Prog.models_empty q93) q97 :);
        have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Move ρ.2) _ _ q131 :); (Transfer.discharge _ _ Move _ _ q132 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93 Type Rack) q133 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q93 Type (EC.Job E)) q135 :)
      have q184 := fun (q140 : ShelfModel.Stage) => have q182 := (fun (q141 : ShelfModel.Sample → EC.Job E) (q142 : Rep q140 (job E) q141) => have q180 := (fun (q143 : ShelfModel.Sample → Rack) (q144 : Rep q140 rack q143) =>
        have q177 := (fun (q145 : Reidx q140) (q146 : (i : ShelfModel.Sample) → Rack.Move (q143 (q145.run i))) (q147 : Rep q145.stage s q146) => have q148 := (@Transfer.Prog.models_push q145.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E)
        (fun ρ => Rack.Move ρ.1.2) Move q20 s (fun i => ⟨⟨PUnit.unit, q143 (q145.run i)⟩, q141 (q145.run i)⟩) q146 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q140 _ _ _ q143 q144 q145)) (@Rep.reidx q140 _ _ _ q141 q142 q145)) q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q143 (q145.run i))
        (@Transfer.Prog.models_empty q145.stage) (Rep.reidx q144 q145) :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i =>
        Rack.tileCount (q143 (q145.run i))) (@Transfer.Prog.models_empty q145.stage) q150 :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Tile _
        (fun i => Fin (Rack.tileCount (q143 (q145.run i)))) (@Transfer.Prog.models_empty q145.stage) q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Level _ (fun i => Fin (q143 (q145.run i)).levels)
        (@Transfer.Prog.models_empty q145.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q145.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q149))) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q145.stage)
        (@Transfer.tr_std q145.stage Type Bool) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Copy _ (fun i => Fin (q143 (q145.run i)).copies) q155 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q145.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q149))) :); have q157 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q156 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q32 _ (fun i => Bool × Fin (q143 (q145.run i)).copies) q154 q157 :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q158 :);
        have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Row _ (fun i => Fin (q143 (q145.run i)).levels × Bool × Fin (q143 (q145.run i)).copies) (@Transfer.Prog.models_empty q145.stage) q159 :);
        have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Col _ (fun i => Rack.Col (q143 (q145.run i))) q160 (@Transfer.Prog.rep_readType _ _ _ _ _ q149) :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Axis _ (fun i => (Fin (q143 (q145.run i)).levels × Bool × Fin (q143 (q145.run i)).copies) × Rack.Col (q143 (q145.run i)))
        (@Transfer.Prog.models_empty q145.stage) q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q141 (q145.run i))) (@Transfer.Prog.models_empty q145.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q145.stage) (@Rep.reidx q140 _ _ _ q141 q142 q145))) :);
        have q165 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q141 (q145.run i)))) q163 q165 :);
        have q167 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Registry E) _ (fun i => (Fin (q143 (q145.run i)).levels × Bool × Fin (q143
        (q145.run i)).copies) × Rack.Col (q143 (q145.run i)) → EC.Grid (EC.Job.d (q141 (q145.run i)))) (@Transfer.Prog.models_empty q145.stage) q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Pod E) _ (fun i =>
        Rack.Pod (q143 (q145.run i)) (q141 (q145.run i))) q168 (@Transfer.Prog.rep_readType _ _ _ q20 _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q149 (@Rep.reidx q140 _ _ _ q141 q142 q145))) :); have q170 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q169 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Cell E) _ (fun i => ((Fin (q143 (q145.run i)).levels × Bool × Fin (q143 (q145.run i)).copies) × Rack.Col (q143
        (q145.run i)) → EC.Grid (EC.Job.d (q141 (q145.run i)))) × Rack.Pod (q143 (q145.run i)) (q141 (q145.run i))) q153 q170 :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q171 :);
        have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q50 _ (fun i => Fin (Rack.tileCount (q143 (q145.run i))) × ((Fin (q143 (q145.run i)).levels × Bool × Fin (q143 (q145.run i)).copies) × Rack.Col (q143
        (q145.run i)) → EC.Grid (EC.Job.d (q141 (q145.run i)))) × Rack.Pod (q143 (q145.run i)) (q141 (q145.run i))) (@Transfer.Prog.models_empty q145.stage) q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q50 _
        (fun i => Fin (Rack.tileCount (q143 (q145.run i))) × ((Fin (q143 (q145.run i)).levels × Bool × Fin (q143 (q145.run i)).copies) × Rack.Col (q143 (q145.run i)) → EC.Grid (EC.Job.d (q141 (q145.run i)))) × Rack.Pod (q143 (q145.run i))
        (q141 (q145.run i))) q173 q172 :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q174 :); have q176 := (@Transfer.Prog.fits q145.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2)
        (fun ρ => Equiv.Perm (Rack.Actor ρ.1.1.2 ρ.1.2)) (fun ρ => Rack.moveActor ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q20 s) (HPerm q50) (fun i => ⟨⟨⟨PUnit.unit, q143
        (q145.run i)⟩, q141 (q145.run i)⟩, q146 i⟩) q148 q175 :); (Transfer.doneBase q145.stage _ q176 :) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q143 (@Transfer.Prog.models_empty q140) q144 :);
        have q179 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Move ρ.2) _ _ q178 :); (Transfer.discharge _ _ Move _ _ q179 q177 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 Type Rack) q180 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 Type (EC.Job E)) q182 :)
      have q201 := fun (q1 : ShelfModel.Stage) => have q199 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q195 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q196 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Move ρ.2) _ _ q195 :); have q197 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 (job E) q4) => have q194 := (fun
        (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Rack.Move (q2 (q6.run i))) (q8 : Rep q6.stage s q7) => have q192 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → Rack.Move (q2 (q6.run (q9.run i))))
        (q11 : Rep q9.stage t q10) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q6.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ (job E) _ (fun i => q4 (q6.run (q9.run i))) q63 (Rep.reidx (Rep.reidx q5 q6) q9) :); have q65 := (@Transfer.Prog.models_push q9.stage
        ((ρ : (_ : PUnit.{1}) × Rack) × Rack.Move ρ.2) (fun ρ => Rack.Move ρ.1.2) Move (Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => Rack.Move ρ.2) Move (Transfer.Prog.push PUnit.{1} (fun ρ => Rack)
        (fixed Rack) Transfer.Prog.empty rack) s) t (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q9.run i))⟩, q7 (q9.run i)⟩) q10 (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q63 (@Rep.reidx _ _ _ s q7 q8 q9)) q11 :);
        have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (instMulElMove._proof_1 s t) _ q65 :); have q67 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q20 (s * t) (fun i =>
        ⟨⟨PUnit.unit, q2 (q6.run (q9.run i))⟩, q4 (q6.run (q9.run i))⟩) (fun i => q7 (q9.run i) * q10 i) q64 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ q67 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Tile _ (fun i => Fin (Rack.tileCount (q2 (q6.run (q9.run i))))) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ tileCount._proof_1 _ q63))) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Level _
        (fun i => Fin (q2 (q6.run (q9.run i))).levels) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q63))) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed Bool) _ (fun i => Bool) (@Transfer.Prog.models_empty q9.stage)
        (@Transfer.tr_std q9.stage Type Bool) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Copy _ (fun i => Fin (q2 (q6.run (q9.run i))).copies) q72 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q63))) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q73 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q32 _ (fun i => Bool × Fin (q2 (q6.run (q9.run i))).copies) q71 q74 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q75 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Row _ (fun i => Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) (@Transfer.Prog.models_empty q9.stage) q76 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Col _ (fun i => Rack.Col (q2 (q6.run (q9.run i)))) q77 (@Transfer.Prog.rep_readType _ _ _ _ _ q63) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Axis _ (fun i => (Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))))
        (@Transfer.Prog.models_empty q9.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (masterN E) _ (fun i => EC.Job.d (q4 (q6.run (q9.run i)))) (@Transfer.Prog.models_empty q9.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q5 q6) q9))) :);
        have q82 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (GridM E) _ (fun i => EC.Grid (EC.Job.d (q4 (q6.run (q9.run i))))) q80 q82 :);
        have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Registry E) _ (fun i => (Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run
        (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run (q9.run i))))) (@Transfer.Prog.models_empty q9.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Pod E) _
        (fun i => Rack.Pod (q2 (q6.run (q9.run i))) (q4 (q6.run (q9.run i)))) q85 (@Transfer.Prog.rep_readType _ _ _ q20 _ q64) :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q86 :);
        have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (Cell E) _ (fun i => ((Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4
        (q6.run (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i))) (q4 (q6.run (q9.run i)))) q70 q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ q50 _ (fun i => Fin (Rack.tileCount (q2 (q6.run (q9.run i)))) × ((Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run
        (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i))) (q4 (q6.run (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q50 _ (fun i => Fin (Rack.tileCount (q2
        (q6.run (q9.run i)))) × ((Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i))) (q4
        (q6.run (q9.run i)))) q90 q89 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q50 _ (fun i => Fin (Rack.tileCount (q2 (q6.run (q9.run i)))) × ((Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run
        (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i))) (q4 (q6.run (q9.run i)))) q91 q89 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q137) _ (@Transfer.Prog.models_push _ _ _ _ q20 t _ q10 q64 q11) :); have q139 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2)
        (HEquiv q50 q50) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q26 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q26 Transfer.Prog.empty q50) q50) q50) (moveActor E t) (fun i => ⟨⟨⟨PUnit.unit, Fin (Rack.tileCount (q2 (q6.run (q9.run i)))) × ((Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2
        (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i))) (q4 (q6.run (q9.run i)))⟩, Fin (Rack.tileCount (q2 (q6.run (q9.run i)))) × ((Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin
        (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i))) (q4 (q6.run (q9.run i)))⟩, Fin (Rack.tileCount (q2 (q6.run (q9.run i)))) × ((Fin
        (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i))) (q4 (q6.run (q9.run i)))⟩)
        (fun i => Rack.moveActor (q4 (q6.run (q9.run i))) (q10 i)) q92 q138 :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q184) _ (@Transfer.Prog.models_push _ _ _ _ q20 s _ _ q64
        (@Rep.reidx _ _ _ s q7 q8 q9)) :); have q186 := (@Transfer.Prog.models_push q9.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv q50 q50) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) (HEquiv q50 q50) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q26 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q26 Transfer.Prog.empty q50) q50) q50) (moveActor E t)) (moveActor E s) (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (Rack.tileCount (q2 (q6.run (q9.run i)))) × ((Fin (q2 (q6.run
        (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i))) (q4 (q6.run (q9.run i)))⟩, Fin (Rack.tileCount
        (q2 (q6.run (q9.run i)))) × ((Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i)))
        (q4 (q6.run (q9.run i)))⟩, Fin (Rack.tileCount (q2 (q6.run (q9.run i)))) × ((Fin (q2 (q6.run (q9.run i))).levels × Bool × Fin (q2 (q6.run (q9.run i))).copies) × Rack.Col (q2 (q6.run (q9.run i))) → EC.Grid (EC.Job.d (q4 (q6.run
        (q9.run i))))) × Rack.Pod (q2 (q6.run (q9.run i))) (q4 (q6.run (q9.run i)))⟩, Rack.moveActor (q4 (q6.run (q9.run i))) (q10 i)⟩) (fun i => Rack.moveActor (q4 (q6.run (q9.run i))) (q7 (q9.run i))) q139 q185 :);
        have q187 := (Transfer.tr_eq _ _ (moveActor E (s * t)) (moveActor E s * moveActor E t) _ _ q68 (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q186) :); have q190 := (fun (q188 : ShelfModel.Sample) => q0 (q2 (q6.run (q9.run q188))) (q4
        (q6.run (q9.run q188))) (q7 (q9.run q188)) (q10 q188) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q187 q190) :) :); (Transfer.discharge _ _ Move _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q6))) q192 :) :); (Transfer.discharge _ _ Move _ _ q196 q194 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
        (EC.Job E)) q197 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q199 :)
      exact Transfer.doneClose _ _ q201); clear s t; intro capture capture s t); exact Rack.moveActor_mul ..

theorem moveActor_shift (s : Move) (x : Stroke E) :
    moveActor E s * actorShift (moveStroke s x) = actorShift x * moveActor E s := by
  (suffices q0 : ∀ (capture : Rack) (capture_1 : EC.Job E) (s : Rack.Move capture) (x : Fin (Rack.tileCount capture) → (Fin capture.levels × Bool × Fin capture.copies) × Rack.Col capture → EC.Grid (EC.Job.d capture_1)), Equiv.trans
     (Rack.actorShift (Rack.moveStroke s x)) (Rack.moveActor capture_1 s) = Equiv.trans (Rack.moveActor capture_1 s) (Rack.actorShift x) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := job E
      let q14 := GermKit.U.standard Type
      let q17 := fixed Bool
      let q21 := ProdObj q17 Copy
      let q30 := masterN E
      let q33 := GridM E
      let q36 := Registry E
      let q42 := Stroke E
      let q43 := Actor E
      let q44 := actorShift (moveStroke s x)
      let q45 := moveActor E s
      let q104 := Transfer.Prog.push ((_ : PUnit.{1}) × Rack) (fun ρ => EC.Job E) (fixed (EC.Job E)) (Transfer.Prog.push PUnit.{1} (fun ρ => Rack) (fixed Rack) Transfer.Prog.empty rack) q6
      have q139 := fun (q73 : ShelfModel.Stage) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q73) (@Transfer.tr_std q73 Type Bool) :); have q137 := (fun
        (q74 : ShelfModel.Sample → Rack) (q75 : Rep q73 rack q74) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q74 (@Transfer.Prog.models_empty q73) q75 :);
        have q79 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q74 i)) (@Transfer.Prog.models_empty q73) q79 :);
        have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Tile _ (fun i => Fin (Rack.tileCount (q74 i))) (@Transfer.Prog.models_empty q73) q81 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q74 i).levels) (@Transfer.Prog.models_empty q73) (@Transfer.Prog.rep_readType q73 _ _ _ _ (@Transfer.Prog.models_push q73 (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q73) (@Transfer.Prog.rep_read q73 _ _ _ _ _ levelCount._proof_1 _ q78))) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Copy _ (fun i => Fin (q74 i).copies) q84
        (@Transfer.Prog.rep_readType q73 _ _ _ _ (@Transfer.Prog.models_push q73 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q73) (@Transfer.Prog.rep_read q73 _ _ _ _ _ copyCount._proof_1 _ q78))) :);
        have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i => Bool × Fin (q74 i).copies) q83 q86 :);
        have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin (q74 i).levels × Bool × Fin (q74 i).copies)
        (@Transfer.Prog.models_empty q73) q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q74 i)) q89 (@Transfer.Prog.rep_readType q73 _ _ _ _ q78) :);
        have q91 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin (q74 i).levels × Bool × Fin (q74 i).copies) × Rack.Col (q74 i))
        (@Transfer.Prog.models_empty q73) q91 :); have q135 := (fun (q76 : ShelfModel.Sample → EC.Job E) (q77 : Rep q73 q6 q76) => have q93 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q6 _ q76
        (@Transfer.Prog.models_empty q73) q77 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => EC.Job.d (q76 i))
        (@Transfer.Prog.models_empty q73) q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => EC.Grid (EC.Job.d
        (q76 i))) q92 q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q36 _ (fun i => (Fin (q74 i).levels × Bool × Fin
        (q74 i).copies) × Rack.Col (q74 i) → EC.Grid (EC.Job.d (q76 i))) q82 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q99 :); have q134 := (fun (q101 : Reidx q73) (q102 : (i : ShelfModel.Sample) → Fin
        (Rack.tileCount (q74 (q101.run i))) → (Fin (q74 (q101.run i)).levels × Bool × Fin (q74 (q101.run i)).copies) × Rack.Col (q74 (q101.run i)) → EC.Grid (EC.Job.d (q76 (q101.run i)))) (q103 : Rep q101.stage (moveStroke s x) q102) =>
        have q105 := (@Transfer.Prog.models_push q101.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid (EC.Job.d ρ.2)) q42 q104
        (moveStroke s x) (fun i => ⟨⟨PUnit.unit, q74 (q101.run i)⟩, q76 (q101.run i)⟩) q102 (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q73 _ _ _ q74 q75 q101)) (@Rep.reidx q73 _ _ q6 q76 q77 q101)) q103 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q74 (q101.run i)) (@Transfer.Prog.models_empty q101.stage)
        (Rep.reidx q75 q101) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q74 (q101.run i)))
        (@Transfer.Prog.models_empty q101.stage) q107 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Tile _ (fun i => Fin (Rack.tileCount (q74
        (q101.run i)))) (@Transfer.Prog.models_empty q101.stage) q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q74 (q101.run i)).levels) (@Transfer.Prog.models_empty q101.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q101.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q106))) :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q101.stage) (@Transfer.tr_std q101.stage Type Bool) :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q14 _ Copy _ (fun i => Fin (q74 (q101.run i)).copies) q112 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q101.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q106))) :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i =>
        Bool × Fin (q74 (q101.run i)).copies) q111 q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin (q74
        (q101.run i)).levels × Bool × Fin (q74 (q101.run i)).copies) (@Transfer.Prog.models_empty q101.stage) q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q74 (q101.run i))) q117
        (@Transfer.Prog.rep_readType _ _ _ _ _ q106) :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin (q74
        (q101.run i)).levels × Bool × Fin (q74 (q101.run i)).copies) × Rack.Col (q74 (q101.run i))) (@Transfer.Prog.models_empty q101.stage) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i =>
        EC.Job.d (q76 (q101.run i))) (@Transfer.Prog.models_empty q101.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q101.stage)
        (@Rep.reidx q73 _ _ q6 q76 q77 q101))) :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => EC.Grid (EC.Job.d (q76
        (q101.run i)))) q120 q122 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q36 _ (fun i => (Fin (q74 (q101.run i)).levels × Bool × Fin
        (q74 (q101.run i)).copies) × Rack.Col (q74 (q101.run i)) → EC.Grid (EC.Job.d (q76 (q101.run i)))) (@Transfer.Prog.models_empty q101.stage) q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Pod E) _ (fun i =>
        Rack.Pod (q74 (q101.run i)) (q76 (q101.run i))) q125 (@Transfer.Prog.rep_readType _ _ _ q104 _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ q106 (@Rep.reidx q73 _ _ q6 q76 q77 q101))) :); have q127 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 × ρ.2) _ _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Cell E) _ (fun i => ((Fin (q74 (q101.run i)).levels × Bool × Fin (q74 (q101.run i)).copies) × Rack.Col (q74 (q101.run i)) → EC.Grid
        (EC.Job.d (q76 (q101.run i)))) × Rack.Pod (q74 (q101.run i)) (q76 (q101.run i))) q110 q127 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q14 _ q43 _ (fun i => Fin (Rack.tileCount (q74 (q101.run i))) × ((Fin (q74 (q101.run i)).levels × Bool × Fin (q74 (q101.run i)).copies) × Rack.Col (q74 (q101.run i)) → EC.Grid (EC.Job.d (q76 (q101.run i)))) × Rack.Pod (q74
        (q101.run i)) (q76 (q101.run i))) (@Transfer.Prog.models_empty q101.stage) q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => Fin (Rack.tileCount (q74 (q101.run i))) × ((Fin (q74
        (q101.run i)).levels × Bool × Fin (q74 (q101.run i)).copies) × Rack.Col (q74 (q101.run i)) → EC.Grid (EC.Job.d (q76 (q101.run i)))) × Rack.Pod (q74 (q101.run i)) (q76 (q101.run i))) q130 q129 :);
        have q132 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q131 :); have q133 := (@Transfer.Prog.fits q101.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × (Fin
        (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid (EC.Job.d ρ.2))) (fun ρ => Equiv.Perm (Rack.Actor ρ.1.1.2 ρ.1.2)) (fun ρ => Rack.actorShift ρ.2) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid (EC.Job.d ρ.2)) q42 q104 (moveStroke s x)) (HPerm q43) (fun i =>
        ⟨⟨⟨PUnit.unit, q74 (q101.run i)⟩, q76 (q101.run i)⟩, q102 i⟩) q105 q132 :); (Transfer.doneBase q101.stage _ q133 :) :); (Transfer.discharge _ _ q42 _ _ q100 q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type
        (EC.Job E)) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type Rack) q137 :)
      let q175 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q104 s
      have q207 := fun (q140 : ShelfModel.Stage) => have q205 := (fun (q141 : ShelfModel.Sample → Rack) (q142 : Rep q140 rack q141) => have q202 := (fun (q143 : Reidx q140) (q144 : (i : ShelfModel.Sample) → Rack.Move (q141 (q143.run i)))
        (q145 : Rep q143.stage s q144) => have q148 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q141 (q143.run i)) (@Transfer.Prog.models_empty q143.stage) (Rep.reidx q142 q143) :);
        have q149 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q141 (q143.run i)))
        (@Transfer.Prog.models_empty q143.stage) q149 :); have q151 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Tile _ (fun i => Fin (Rack.tileCount (q141
        (q143.run i)))) (@Transfer.Prog.models_empty q143.stage) q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q141 (q143.run i)).levels) (@Transfer.Prog.models_empty q143.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q143.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q148))) :);
        have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q143.stage) (@Transfer.tr_std q143.stage Type Bool) :); have q155 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q14 _ Copy _ (fun i => Fin (q141 (q143.run i)).copies) q154 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q143.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q148))) :); have q156 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i =>
        Bool × Fin (q141 (q143.run i)).copies) q153 q156 :); have q158 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin (q141
        (q143.run i)).levels × Bool × Fin (q141 (q143.run i)).copies) (@Transfer.Prog.models_empty q143.stage) q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q141 (q143.run i))) q159
        (@Transfer.Prog.rep_readType _ _ _ _ _ q148) :); have q161 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin (q141
        (q143.run i)).levels × Bool × Fin (q141 (q143.run i)).copies) × Rack.Col (q141 (q143.run i))) (@Transfer.Prog.models_empty q143.stage) q161 :); have q200 := (fun (q146 : ShelfModel.Sample → EC.Job E)
        (q147 : Rep q143.stage q6 q146) => have q163 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q6 _ q146 (@Transfer.Prog.models_empty q143.stage) q147 :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _
        (masterN._proof_1 E) _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => EC.Job.d (q146 i)) (@Transfer.Prog.models_empty q143.stage) q164 :); have q166 := (Transfer.Prog.rep_readType _
        (fun ρ => EC.Grid ρ.2) _ _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => EC.Grid (EC.Job.d (q146 i))) q162 q166 :); have q168 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q36 _ (fun i => (Fin (q141 (q143.run i)).levels × Bool × Fin (q141 (q143.run i)).copies) × Rack.Col (q141 (q143.run i)) → EC.Grid (EC.Job.d
        (q146 i))) q152 q168 :); have q170 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q169 :); have q199 := (fun (q171 : Reidx q143.stage) (q172 : (i : ShelfModel.Sample) → Fin (Rack.tileCount (q141 (q143.run
        (q171.run i)))) → (Fin (q141 (q143.run (q171.run i))).levels × Bool × Fin (q141 (q143.run (q171.run i))).copies) × Rack.Col (q141 (q143.run (q171.run i))) → EC.Grid (EC.Job.d (q146 (q171.run i)))) (q173 : Rep q171.stage x q172) =>
        have q174 := (@Transfer.Prog.models_push q171.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Rack.Move ρ.1.2) Move q104 s (fun i => ⟨⟨PUnit.unit, q141 (q143.run (q171.run i))⟩, q146 (q171.run i)⟩) (fun i => q144
        (q171.run i)) (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx q142 q143) q171))
        (@Rep.reidx _ _ _ q6 q146 q147 q171)) (Rep.reidx q145 q171) :); have q176 := (@Transfer.Prog.models_push q171.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Fin
        (Rack.tileCount ρ.1.1.2) → (Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) × Rack.Col ρ.1.1.2 → EC.Grid (EC.Job.d ρ.1.2)) q42 q175 x (fun i => ⟨⟨⟨PUnit.unit, q141 (q143.run (q171.run i))⟩, q146 (q171.run i)⟩, q144
        (q171.run i)⟩) q172 q174 q173 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q141 (q143.run (q171.run i))) (@Transfer.Prog.models_empty q171.stage) (Rep.reidx
        (Rep.reidx q142 q143) q171) :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q141 (q143.run
        (q171.run i)))) (@Transfer.Prog.models_empty q171.stage) q178 :); have q180 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Tile _ (fun i => Fin
        (Rack.tileCount (q141 (q143.run (q171.run i))))) (@Transfer.Prog.models_empty q171.stage) q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q141 (q143.run (q171.run i))).levels)
        (@Transfer.Prog.models_empty q171.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q171.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q177))) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q171.stage)
        (@Transfer.tr_std q171.stage Type Bool) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Copy _ (fun i => Fin (q141 (q143.run (q171.run i))).copies) q183 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q171.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q177))) :); have q185 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q184 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i => Bool × Fin (q141 (q143.run (q171.run i))).copies) q182 q185 :); have q187 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin (q141 (q143.run (q171.run i))).levels × Bool × Fin (q141 (q143.run (q171.run i))).copies)
        (@Transfer.Prog.models_empty q171.stage) q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q141 (q143.run (q171.run i)))) q188 (@Transfer.Prog.rep_readType _ _ _ _ _ q177) :);
        have q190 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin (q141 (q143.run (q171.run i))).levels × Bool × Fin (q141 (q143.run
        (q171.run i))).copies) × Rack.Col (q141 (q143.run (q171.run i)))) (@Transfer.Prog.models_empty q171.stage) q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => EC.Job.d (q146 (q171.run i)))
        (@Transfer.Prog.models_empty q171.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q171.stage)
        (@Rep.reidx _ _ _ q6 q146 q147 q171))) :); have q193 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => EC.Grid (EC.Job.d (q146
        (q171.run i)))) q191 q193 :); have q195 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q194 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q36 _ (fun i => (Fin (q141 (q143.run
        (q171.run i))).levels × Bool × Fin (q141 (q143.run (q171.run i))).copies) × Rack.Col (q141 (q143.run (q171.run i))) → EC.Grid (EC.Job.d (q146 (q171.run i)))) q181 q195 :); have q197 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q196 :); have q198 := (@Transfer.Prog.fits q171.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) × (Fin
        (Rack.tileCount ρ.1.1.2) → (Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) × Rack.Col ρ.1.1.2 → EC.Grid (EC.Job.d ρ.1.2))) (fun ρ => Rack.Stroke ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Rack.moveStroke ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Fin (Rack.tileCount ρ.1.1.2) → (Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) × Rack.Col ρ.1.1.2 → EC.Grid (EC.Job.d ρ.1.2)) q42 q175 x) q42 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q141 (q143.run (q171.run i))⟩, q146 (q171.run i)⟩, q144 (q171.run i)⟩, q172 i⟩) q176 q197 :); (Transfer.doneBase q171.stage _ q198 :) :); (Transfer.discharge _ _ q42 _ _ q170 q199 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q143.stage Type (EC.Job E)) q200 :) :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q141 (@Transfer.Prog.models_empty q140) q142 :);
        have q204 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Move ρ.2) _ _ q203 :); (Transfer.discharge _ _ Move _ _ q204 q202 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 Type Rack) q205 :)
      let q212 := HEquiv q43 q43
      have q258 := fun (q214 : ShelfModel.Stage) => have q256 := (fun (q215 : ShelfModel.Sample → EC.Job E) (q216 : Rep q214 q6 q215) => have q254 := (fun (q217 : ShelfModel.Sample → Rack) (q218 : Rep q214 rack q217) => have q251 := (fun
        (q219 : Reidx q214) (q220 : (i : ShelfModel.Sample) → Rack.Move (q217 (q219.run i))) (q221 : Rep q219.stage s q220) => have q222 := (@Transfer.Prog.models_push q219.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ =>
        Rack.Move ρ.1.2) Move q104 s (fun i => ⟨⟨PUnit.unit, q217 (q219.run i)⟩, q215 (q219.run i)⟩) q220 (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q214 _ _ _ q217 q218 q219)) (@Rep.reidx q214 _ _ q6 q215 q216 q219)) q221 :); have q223 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q217 (q219.run i))
        (@Transfer.Prog.models_empty q219.stage) (Rep.reidx q218 q219) :); have q224 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q223 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i =>
        Rack.tileCount (q217 (q219.run i))) (@Transfer.Prog.models_empty q219.stage) q224 :); have q226 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q225 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Tile _
        (fun i => Fin (Rack.tileCount (q217 (q219.run i)))) (@Transfer.Prog.models_empty q219.stage) q226 :); have q228 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q217 (q219.run i)).levels)
        (@Transfer.Prog.models_empty q219.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q219.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q223))) :); have q229 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q219.stage)
        (@Transfer.tr_std q219.stage Type Bool) :); have q230 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Copy _ (fun i => Fin (q217 (q219.run i)).copies) q229 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q219.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q223))) :); have q231 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q230 :);
        have q232 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i => Bool × Fin (q217 (q219.run i)).copies) q228 q231 :); have q233 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q232 :);
        have q234 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin (q217 (q219.run i)).levels × Bool × Fin (q217 (q219.run i)).copies) (@Transfer.Prog.models_empty q219.stage) q233 :);
        have q235 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q217 (q219.run i))) q234 (@Transfer.Prog.rep_readType _ _ _ _ _ q223) :); have q236 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q235 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin (q217 (q219.run i)).levels × Bool × Fin (q217 (q219.run i)).copies) × Rack.Col (q217 (q219.run i)))
        (@Transfer.Prog.models_empty q219.stage) q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => EC.Job.d (q215 (q219.run i))) (@Transfer.Prog.models_empty q219.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q219.stage) (@Rep.reidx q214 _ _ q6 q215 q216 q219))) :);
        have q239 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => EC.Grid (EC.Job.d (q215 (q219.run i)))) q237 q239 :);
        have q241 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q240 :); have q242 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q36 _ (fun i => (Fin (q217 (q219.run i)).levels × Bool × Fin (q217
        (q219.run i)).copies) × Rack.Col (q217 (q219.run i)) → EC.Grid (EC.Job.d (q215 (q219.run i)))) (@Transfer.Prog.models_empty q219.stage) q241 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Pod E) _ (fun i =>
        Rack.Pod (q217 (q219.run i)) (q215 (q219.run i))) q242 (@Transfer.Prog.rep_readType _ _ _ q104 _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ q223 (@Rep.reidx q214 _ _ q6 q215 q216 q219))) :);
        have q244 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q243 :); have q245 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Cell E) _ (fun i => ((Fin (q217 (q219.run i)).levels × Bool × Fin (q217
        (q219.run i)).copies) × Rack.Col (q217 (q219.run i)) → EC.Grid (EC.Job.d (q215 (q219.run i)))) × Rack.Pod (q217 (q219.run i)) (q215 (q219.run i))) q227 q244 :); have q246 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q245 :); have q247 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => Fin (Rack.tileCount (q217 (q219.run i))) × ((Fin (q217 (q219.run i)).levels × Bool × Fin (q217
        (q219.run i)).copies) × Rack.Col (q217 (q219.run i)) → EC.Grid (EC.Job.d (q215 (q219.run i)))) × Rack.Pod (q217 (q219.run i)) (q215 (q219.run i))) (@Transfer.Prog.models_empty q219.stage) q246 :);
        have q248 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => Fin (Rack.tileCount (q217 (q219.run i))) × ((Fin (q217 (q219.run i)).levels × Bool × Fin (q217 (q219.run i)).copies) × Rack.Col (q217
        (q219.run i)) → EC.Grid (EC.Job.d (q215 (q219.run i)))) × Rack.Pod (q217 (q219.run i)) (q215 (q219.run i))) q247 q246 :); have q249 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q248 :);
        have q250 := (@Transfer.Prog.fits q219.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Equiv.Perm (Rack.Actor ρ.1.1.2 ρ.1.2)) (fun ρ => Rack.moveActor ρ.1.2 ρ.2) q175 (HPerm q43) (fun i =>
        ⟨⟨⟨PUnit.unit, q217 (q219.run i)⟩, q215 (q219.run i)⟩, q220 i⟩) q222 q249 :); (Transfer.doneBase q219.stage _ q250 :) :); have q252 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q217
        (@Transfer.Prog.models_empty q214) q218 :); have q253 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Move ρ.2) _ _ q252 :); (Transfer.discharge _ _ Move _ _ q253 q251 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q214 Type Rack) q254 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q214 Type (EC.Job E)) q256 :)
      have q327 := fun (q262 : ShelfModel.Stage) => have q273 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q262) (@Transfer.tr_std q262 Type Bool) :); have q325 := (fun
        (q263 : ShelfModel.Sample → Rack) (q264 : Rep q262 rack q263) => have q267 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q263 (@Transfer.Prog.models_empty q262) q264 :);
        have q268 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q267 :); have q269 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q263 i))
        (@Transfer.Prog.models_empty q262) q268 :); have q270 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q269 :); have q271 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Tile _ (fun i => Fin (Rack.tileCount (q263 i)))
        (@Transfer.Prog.models_empty q262) q270 :); have q272 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q263 i).levels) (@Transfer.Prog.models_empty q262) (@Transfer.Prog.rep_readType q262 _ _ _ _
        (@Transfer.Prog.models_push q262 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q262) (@Transfer.Prog.rep_read q262 _ _ _ _ _ levelCount._proof_1 _ q267))) :); have q274 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q14 _ Copy _ (fun i => Fin (q263 i).copies) q273 (@Transfer.Prog.rep_readType q262 _ _ _ _ (@Transfer.Prog.models_push q262 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q262)
        (@Transfer.Prog.rep_read q262 _ _ _ _ _ copyCount._proof_1 _ q267))) :); have q275 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q274 :); have q276 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i =>
        Bool × Fin (q263 i).copies) q272 q275 :); have q277 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q276 :); have q278 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin
        (q263 i).levels × Bool × Fin (q263 i).copies) (@Transfer.Prog.models_empty q262) q277 :); have q279 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q263 i)) q278
        (@Transfer.Prog.rep_readType q262 _ _ _ _ q267) :); have q280 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q279 :); have q281 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin
        (q263 i).levels × Bool × Fin (q263 i).copies) × Rack.Col (q263 i)) (@Transfer.Prog.models_empty q262) q280 :); have q323 := (fun (q265 : ShelfModel.Sample → EC.Job E) (q266 : Rep q262 q6 q265) =>
        have q282 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q6 _ q265 (@Transfer.Prog.models_empty q262) q266 :); have q283 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q282 :);
        have q284 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => EC.Job.d (q265 i)) (@Transfer.Prog.models_empty q262) q283 :); have q285 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q284 :);
        have q286 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => EC.Grid (EC.Job.d (q265 i))) q281 q285 :); have q287 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q286 :);
        have q288 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q36 _ (fun i => (Fin (q263 i).levels × Bool × Fin (q263 i).copies) × Rack.Col (q263 i) → EC.Grid (EC.Job.d (q265 i))) q271 q287 :);
        have q289 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q288 :); have q322 := (fun (q290 : Reidx q262) (q291 : (i : ShelfModel.Sample) → Fin (Rack.tileCount (q263 (q290.run i))) → (Fin (q263
        (q290.run i)).levels × Bool × Fin (q263 (q290.run i)).copies) × Rack.Col (q263 (q290.run i)) → EC.Grid (EC.Job.d (q265 (q290.run i)))) (q292 : Rep q290.stage x q291) => have q293 := (@Transfer.Prog.models_push q290.stage
        ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid (EC.Job.d ρ.2)) q42 q104 x (fun i => ⟨⟨PUnit.unit, q263 (q290.run i)⟩, q265
        (q290.run i)⟩) q291 (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q262 _ _ _ q263 q264 q290))
        (@Rep.reidx q262 _ _ q6 q265 q266 q290)) q292 :); have q294 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q263 (q290.run i)) (@Transfer.Prog.models_empty q290.stage) (Rep.reidx q264 q290) :);
        have q295 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q294 :); have q296 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q263 (q290.run i)))
        (@Transfer.Prog.models_empty q290.stage) q295 :); have q297 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q296 :); have q298 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Tile _ (fun i => Fin (Rack.tileCount (q263
        (q290.run i)))) (@Transfer.Prog.models_empty q290.stage) q297 :); have q299 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q263 (q290.run i)).levels) (@Transfer.Prog.models_empty q290.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q290.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q294))) :);
        have q300 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q290.stage) (@Transfer.tr_std q290.stage Type Bool) :); have q301 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q14 _ Copy _ (fun i => Fin (q263 (q290.run i)).copies) q300 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q290.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q294))) :); have q302 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q301 :); have q303 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i =>
        Bool × Fin (q263 (q290.run i)).copies) q299 q302 :); have q304 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q303 :); have q305 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin (q263
        (q290.run i)).levels × Bool × Fin (q263 (q290.run i)).copies) (@Transfer.Prog.models_empty q290.stage) q304 :); have q306 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q263 (q290.run i))) q305
        (@Transfer.Prog.rep_readType _ _ _ _ _ q294) :); have q307 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q306 :); have q308 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin (q263
        (q290.run i)).levels × Bool × Fin (q263 (q290.run i)).copies) × Rack.Col (q263 (q290.run i))) (@Transfer.Prog.models_empty q290.stage) q307 :); have q309 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i =>
        EC.Job.d (q265 (q290.run i))) (@Transfer.Prog.models_empty q290.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q290.stage)
        (@Rep.reidx q262 _ _ q6 q265 q266 q290))) :); have q310 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q309 :); have q311 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => EC.Grid (EC.Job.d (q265
        (q290.run i)))) q308 q310 :); have q312 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q311 :); have q313 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q36 _ (fun i => (Fin (q263
        (q290.run i)).levels × Bool × Fin (q263 (q290.run i)).copies) × Rack.Col (q263 (q290.run i)) → EC.Grid (EC.Job.d (q265 (q290.run i)))) (@Transfer.Prog.models_empty q290.stage) q312 :); have q314 := (Transfer.Prog.models_push _
        (fun ρ => Type) q14 _ (Pod E) _ (fun i => Rack.Pod (q263 (q290.run i)) (q265 (q290.run i))) q313 (@Transfer.Prog.rep_readType _ _ _ q104 _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ q294
        (@Rep.reidx q262 _ _ q6 q265 q266 q290))) :); have q315 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q314 :); have q316 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Cell E) _ (fun i => ((Fin (q263
        (q290.run i)).levels × Bool × Fin (q263 (q290.run i)).copies) × Rack.Col (q263 (q290.run i)) → EC.Grid (EC.Job.d (q265 (q290.run i)))) × Rack.Pod (q263 (q290.run i)) (q265 (q290.run i))) q298 q315 :);
        have q317 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q316 :); have q318 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => Fin (Rack.tileCount (q263 (q290.run i))) × ((Fin (q263
        (q290.run i)).levels × Bool × Fin (q263 (q290.run i)).copies) × Rack.Col (q263 (q290.run i)) → EC.Grid (EC.Job.d (q265 (q290.run i)))) × Rack.Pod (q263 (q290.run i)) (q265 (q290.run i)))
        (@Transfer.Prog.models_empty q290.stage) q317 :); have q319 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => Fin (Rack.tileCount (q263 (q290.run i))) × ((Fin (q263 (q290.run i)).levels × Bool × Fin (q263
        (q290.run i)).copies) × Rack.Col (q263 (q290.run i)) → EC.Grid (EC.Job.d (q265 (q290.run i)))) × Rack.Pod (q263 (q290.run i)) (q265 (q290.run i))) q318 q317 :); have q320 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 ≃ ρ.2) _ _ q319 :); have q321 := (@Transfer.Prog.fits q290.stage ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × (Fin (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid
        (EC.Job.d ρ.2))) (fun ρ => Equiv.Perm (Rack.Actor ρ.1.1.2 ρ.1.2)) (fun ρ => Rack.actorShift ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ => Fin
        (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid (EC.Job.d ρ.2)) q42 q104 x) (HPerm q43) (fun i => ⟨⟨⟨PUnit.unit, q263 (q290.run i)⟩, q265 (q290.run i)⟩, q291 i⟩) q293 q320 :);
        (Transfer.doneBase q290.stage _ q321 :) :); (Transfer.discharge _ _ q42 _ _ q289 q322 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q262 Type (EC.Job E)) q323 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q262 Type Rack) q325 :)
      have q345 := fun (q1 : ShelfModel.Stage) => have q343 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q339 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q340 := (Transfer.Prog.rep_readType _ (fun ρ => Rack.Move ρ.2) _ _ q339 :); have q341 := (fun (q4 : ShelfModel.Sample → EC.Job E) (q5 : Rep q1 q6 q4) => have q338 := (fun (q7 : Reidx q1)
        (q8 : (i : ShelfModel.Sample) → Rack.Move (q2 (q7.run i))) (q9 : Rep q7.stage s q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage)
        (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Tile _ (fun i => Fin (Rack.tileCount (q2
        (q7.run i)))) (@Transfer.Prog.models_empty q7.stage) q13 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q2 (q7.run i)).levels) (@Transfer.Prog.models_empty q7.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q10))) :);
        have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q7.stage) (@Transfer.tr_std q7.stage Type Bool) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q14 _ Copy _ (fun i => Fin (q2 (q7.run i)).copies) q18 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q7.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q10))) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i =>
        Bool × Fin (q2 (q7.run i)).copies) q16 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin (q2
        (q7.run i)).levels × Bool × Fin (q2 (q7.run i)).copies) (@Transfer.Prog.models_empty q7.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q2 (q7.run i))) q24
        (@Transfer.Prog.rep_readType _ _ _ _ _ q10) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin (q2
        (q7.run i)).levels × Bool × Fin (q2 (q7.run i)).copies) × Rack.Col (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => EC.Job E) (fixed (EC.Job E)) _ q6 _ (fun i => q4
        (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (masterN._proof_1 E) _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i =>
        EC.Job.d (q4 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i =>
        EC.Grid (EC.Job.d (q4 (q7.run i)))) q27 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q36 _ (fun i => (Fin (q2
        (q7.run i)).levels × Bool × Fin (q2 (q7.run i)).copies) × Rack.Col (q2 (q7.run i)) → EC.Grid (EC.Job.d (q4 (q7.run i)))) q15 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q337 := (fun
        (q39 : Reidx q7.stage) (q40 : (i : ShelfModel.Sample) → Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) → (Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run
        (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) (q41 : Rep q39.stage x q40) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ (fun i => q2 (q7.run (q39.run i)))
        (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q3 q7) q39) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _
        (fun i => Rack.tileCount (q2 (q7.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q14 _ Tile _ (fun i => Fin (Rack.tileCount (q2 (q7.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Level _ (fun i => Fin (q2 (q7.run
        (q39.run i))).levels) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q39.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ levelCount._proof_1 _ q46))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q17 _ (fun i => Bool) (@Transfer.Prog.models_empty q39.stage)
        (@Transfer.tr_std q39.stage Type Bool) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Copy _ (fun i => Fin (q2 (q7.run (q39.run i))).copies) q52 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ copyCount._proof_1 _ q46))) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q21 _ (fun i => Bool × Fin (q2 (q7.run (q39.run i))).copies) q51 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Row _ (fun i => Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies)
        (@Transfer.Prog.models_empty q39.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Col _ (fun i => Rack.Col (q2 (q7.run (q39.run i)))) q57 (@Transfer.Prog.rep_readType _ _ _ _ _ q46) :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Axis _ (fun i => (Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run
        (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q30 _ (fun i => EC.Job.d (q4 (q7.run (q39.run i))))
        (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (masterN._proof_1 E) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ q6 _
        (Rep.reidx q5 q7) q39))) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => EC.Grid ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q33 _ (fun i => EC.Grid (EC.Job.d (q4 (q7.run
        (q39.run i))))) q60 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q36 _ (fun i => (Fin (q2 (q7.run
        (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q64 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Pod E) _ (fun i => Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))) q65 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ q46 (@Rep.reidx _ _ _ q6 _ (Rep.reidx q5 q7) q39))) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q14 _ (Cell E) _ (fun i => ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run
        (q39.run i))) (q4 (q7.run (q39.run i)))) q50 q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => Fin (Rack.tileCount (q2
        (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i)))
        (q4 (q7.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run
        (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))) q70 q69 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2
        (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))) q71 q69 :); have q208 := (@Transfer.Prog.models_push q39.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Rack) × EC.Job E) × Rack.Move ρ.1.2) (fun ρ => Fin (Rack.tileCount ρ.1.1.2) → (Fin ρ.1.1.2.levels × Bool × Fin ρ.1.1.2.copies) × Rack.Col ρ.1.1.2 → EC.Grid (EC.Job.d ρ.1.2)) q42 q175 x (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q7.run (q39.run i))⟩, q4 (q7.run (q39.run i))⟩, q8 (q39.run i)⟩) q40 (@Transfer.Prog.models_push _ _ _ _ q104 s _ _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ q46 (@Rep.reidx _ _ _ q6 _ (Rep.reidx q5 q7) q39))
        (@Rep.reidx _ _ _ s q8 q9 q39)) q41 :); have q209 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q207) _ q208 :); have q210 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Rack) × EC.Job E) (fun ρ =>
        Fin (Rack.tileCount ρ.1.2) → (Fin ρ.1.2.levels × Bool × Fin ρ.1.2.copies) × Rack.Col ρ.1.2 → EC.Grid (EC.Job.d ρ.2)) q42 q104 (moveStroke s x) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q39.run i))⟩, q4 (q7.run (q39.run i))⟩) (fun i =>
        Rack.moveStroke (q8 (q39.run i)) (q40 i)) (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ q46 (@Rep.reidx _ _ _ q6 _ (Rep.reidx q5 q7) q39)) q209 :); have q211 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q139) _ q210 :); have q213 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q212 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => Type) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty q43) q43) q43) q44 (fun i => ⟨⟨⟨PUnit.unit, Fin (Rack.tileCount (q2 (q7.run
        (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4
        (q7.run (q39.run i)))⟩, Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run
        (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩, Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2
        (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩) (fun i => Rack.actorShift (Rack.moveStroke (q8 (q39.run i)) (q40 i))) q72 q211 :);
        have q259 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q258) _ (@Transfer.Prog.models_push _ _ _ _ q104 s _ _ (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ q46 (@Rep.reidx _ _ _ q6 _ (Rep.reidx q5 q7) q39))
        (@Rep.reidx _ _ _ s q8 q9 q39)) :); have q260 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q212 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q212 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q14
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty q43) q43) q43) q44) q45 (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run
        (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩, Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2
        (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩, Fin
        (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2
        (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩, Rack.actorShift (Rack.moveStroke (q8 (q39.run i)) (q40 i))⟩) (fun i => Rack.moveActor (q4 (q7.run (q39.run i))) (q8 (q39.run i))) q213 q259 :);
        have q261 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q43 q43 q43 q44 q45) _ q260 :); have q328 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q327) _ (@Transfer.Prog.models_push _ _ _ q42 q104 x _ q40
        (@Transfer.Prog.models_push _ _ _ _ _ q6 _ _ q46 (@Rep.reidx _ _ _ q6 _ (Rep.reidx q5 q7) q39)) q41) :); have q329 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
        ρ.1.1.2 ≃ ρ.1.2) q212 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q14 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q14 Transfer.Prog.empty q43) q43) q43) q45 (fun i => ⟨⟨⟨PUnit.unit, Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run
        (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩, Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2
        (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩, Fin (Rack.tileCount (q2 (q7.run
        (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4
        (q7.run (q39.run i)))⟩) (fun i => Rack.moveActor (q4 (q7.run (q39.run i))) (q8 (q39.run i))) q72 q259 :); have q330 := (@Transfer.Prog.models_push q39.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q212 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 ≃ ρ.1.2) q212 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty q43) q43) q43) q45) (actorShift x)
        (fun i => ⟨⟨⟨⟨PUnit.unit, Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run
        (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩, Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2
        (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩, Fin (Rack.tileCount (q2 (q7.run (q39.run i)))) × ((Fin (q2 (q7.run
        (q39.run i))).levels × Bool × Fin (q2 (q7.run (q39.run i))).copies) × Rack.Col (q2 (q7.run (q39.run i))) → EC.Grid (EC.Job.d (q4 (q7.run (q39.run i))))) × Rack.Pod (q2 (q7.run (q39.run i))) (q4 (q7.run (q39.run i)))⟩, Rack.moveActor
        (q4 (q7.run (q39.run i))) (q8 (q39.run i))⟩) (fun i => Rack.actorShift (q40 i)) q329 q328 :); have q331 := (Transfer.Prog.rep_read _ _ _ _ _ (@hetrans._proof_1 q43 q43 q43 q45 (actorShift x)) _ q330 :);
        have q332 := (Transfer.tr_eq _ _ (q45 * q44) (actorShift x * q45) _ _ q261 q331 :); have q335 := (fun (q333 : ShelfModel.Sample) => q0 (q2 (q7.run (q39.run q333))) (q4 (q7.run (q39.run q333))) (q8 (q39.run q333)) (q40 q333) :);
        (Transfer.doneBase q39.stage _ (Transfer.finish _ _ q332 q335) :) :); (Transfer.discharge _ _ q42 _ _ q38 q337 :) :); (Transfer.discharge _ _ Move _ _ q340 q338 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type
        (EC.Job E)) q341 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q343 :)
      exact Transfer.doneClose _ _ q345); clear s x; intro capture capture s x); exact Rack.moveActor_shift ..

instance Rack.tiles (r : Rack) : Nonempty r.Tile := Fin.pos_iff_nonempty.mp (Frames.length_pos _)

instance hasTile : Nonempty Tile := by (suffices q0 : ∀ (capture : Rack), Nonempty (Fin (Rack.tileCount capture)) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Rack) (fixed Rack) _ rack _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ tileCount _
                                             (fun i => Rack.tileCount (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q9 := (Transfer.finish _ _
                                             (Transfer.tr_nonempty Tile _ q7) (fun (q8 : ShelfModel.Sample) => q0 (q2 q8)) :); (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q10 :)
                                           exact Transfer.doneClose _ _ q12); intro capture); exact Rack.tiles _

example : Nonempty (Actor E) := inferInstance
example : HFinite (Actor E) := inferInstance

theorem actor_log (E : EC.Env) :
    hlog (hcard (Actor E)) ≺ Slack 680000000 := by
  change Ramp.info (Tile ×ᵢ Cell E) ≺ _
  rw [Ramp.info_prod]
  have : Ramp.info Tile = hlog tileCount := by (suffices q0 : ∀ (capture : Rack), Real.log (Nat.cast (Nat.card (Fin (Rack.tileCount capture)))) = Real.log (Nat.cast (Rack.tileCount capture)) from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard Tile)
                                                   have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Rack) (q3 : Rep q1 rack q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Rack)
                                                     (fixed Rack) _ rack _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ tileCount._proof_1 _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     ℕ) (fixed ℕ) _ tileCount _ (fun i => Rack.tileCount (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :);
                                                     have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Tile _ (fun i => Fin (Rack.tileCount (q2 i))) (@Transfer.Prog.models_empty q1) q8 :);
                                                     have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 Tile) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard Tile) _ (fun i => Nat.card (Fin
                                                     (Rack.tileCount (q2 i)))) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard Tile)) _ (fun i => Nat.cast (Nat.card
                                                     (Fin (Rack.tileCount (q2 i))))) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q11) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast
                                                     (hcard Tile))) _ q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast tileCount) _ q7 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                     (fixed ℝ) _ (hnatCast tileCount) _ (fun i => Nat.cast (Rack.tileCount (q2 i))) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
                                                     (hnatCast tileCount)) _ q15 :); have q17 := (Transfer.tr_eq _ _ (Ramp.info Tile) (hlog (hnatCast tileCount)) _ _ q13 q16 :); have q19 := (Transfer.finish _ _ q17 (fun
                                                     (q18 : ShelfModel.Sample) => q0 (q2 q18)) :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Rack) q20 :)
                                                   exact Transfer.doneClose _ _ q22); intro capture); simp
  rw [this]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := hlog (hnatCast tileCount)
   let q4 := q3 + Ramp.info (Cell E)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
   let q12 := Tropic.Step.two q7
   have q14 := @Nat.le_of_ble_eq_true (Nat.succ 680000000) 687000000 rfl
   let q15 := Slack 687000000
   have q16 := @Iff.mp _ (¬Tropic.Cmp q7 q15 (Slack 680000000) q8) (@Iff.refl _) (Slack_gap q14)
   let q17 := Q 500
   let q18 : (Tropic.Basis q7) := { base := 16019, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => Slack 680000000) fun h => q4)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => hlog
                                      (hnatCast (hcard (Cell E)))) fun h => q15) (Tropic.fork q7 5 (fun h => Tropic.Step.cost q7 q15) fun h => q3))) (Tropic.fork q7 9 (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q3 (m ^ 4))
     (Tropic.fork q7 8 (fun h => m ^ 4) fun h => q17)) (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => q17 ^ 1000) fun h => Tropic.Step.cost q7 q17) (Tropic.fork q7 12 (fun h => Q 509999999) fun h => Tropic.Step.cost q7 (Q 509999999)))) }
   have q19 := Tropic.spot_intro q7 q18 1 (Slack 680000000) 16019 rfl rfl
   have q21 := Tropic.spot_intro q7 q18 3 (hlog (hnatCast (hcard (Cell E)))) 16019 rfl rfl
   have q23 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q3 _ (@Tropic.spot_intro q7 q18 6 q3 16019 rfl rfl) _ _ q21 q4 _ (Tropic.spot_intro q7 q18 2 q4 16019 rfl rfl) rfl))
   have q25 := Tropic.spot_intro q7 q18 10 (q17 ^ 1000 :) 16019 rfl rfl
   let q27 := Tropic.Step.zero q7
   have q29 := fun (q26 : Tropic.Good q7 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q7 true true q17) (Tropic.Op.ltNot q7 q27 q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q17 true q26)
   have q30 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q18 9 q17 16019 rfl rfl) _ _ q25 _ rfl q29
   let q31 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q17) (Q 509999999)
   have q32 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q30) 4
   have q33 := Tropic.spot_intro q7 q18 8 (m ^ 4 :) 16019 rfl rfl
   have q37 := fun (q34 : (Tropic.Good q7 false false (q17 ^ 1000) :)) => have q35 := (Tropic.Step.of_zero q7 q17 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q17 _ 999 rfl) q34) :);
     (@Iff.mp (0 < q17) (¬Tropic.Good q7 true true q17) (Tropic.Op.ltNot q7 q27 q17) (@And.left _ _ (@Q_large _)) q35 :)
   have q38 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.ofPow _ _ _ _ q25 _ _ q33 _ rfl q37)
   have q40 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q31 _ _ (@Tropic.Mag.rootMark q7 q31))
   have q41 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q18 11 _ 16019 rfl rfl) q40
   have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q41 4000) _ (@Tropic.Mag.times q7 q18 q31 _ (@Tropic.Mag.weak q7 q18 q31 q12 q17 _ (Tropic.spot_intro q7 q18 9 q17 16019 rfl rfl) _ _
     (@Tropic.spot_intro q7 q18 11 _ 16019 rfl rfl) (@Tropic.Step.cost_lb q7 q17) q29 (@Tropic.Mag.twoMark q7 q31)) 4000)
   have q46 := Tropic.spot_intro q7 q18 7 (Tropic.Op.sub q7 q3 (m ^ 4) :) 16019 rfl rfl
   have q47 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q3 (m ^ 4)) :) (Tropic.Op.leSub q7 q3 (m ^ 4 :)) (@And.right _ _ tileCount_log)
   have q58 := Tropic.spot_intro q7 q18 12 (Q 509999999) 16019 rfl rfl
   have q59 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q18 0 q8 16019 rfl rfl)
   have q60 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q18 13 _ 16019 rfl rfl) (@Tropic.Mag.rightMark q7 q31 _ _ (@Tropic.Mag.rootMark q7 q31))
   have q61 := @Nat.le_of_ble_eq_true (Nat.succ 500) 509999999 rfl
   have q62 := @Iff.mp _ (¬Tropic.Cmp q7 q17 (Q 509999999) q8) (@Iff.refl _) (Q_gap q61)
   have q63 := Tropic.Mag.weak _ _ _ q12 _ _ q58 _ _ (@Tropic.spot_intro q7 q18 13 _ 16019 rfl rfl) (Tropic.Step.cost_lb q7 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q7 q31)
   have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q59) _ (Tropic.Mag.plus _ _ _ _ q60 _ q63)
   have q65 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 12))))))) 16019 rfl rfl
   have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 16019 rfl rfl) _ _ q58 q62 q10 _ q64 q65
   have q67 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q15 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q68 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q31 _ _ (@Tropic.Mag.rootMark q7 q31))
   have q69 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q18 5 _ 16019 rfl rfl) q68
   have q72 := fun (q70 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q27 q15) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q7 q15 true q70)
   have q73 := Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q7 q18 4 q15 16019 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 5 _ 16019 rfl rfl) (Tropic.Step.cost_lb q7 q15) q72 (Tropic.Mag.twoMark q7 q31)
   have q74 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q59) _ (Tropic.Mag.plus _ _ _ _ q69 _ q73)
   have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 16019 rfl rfl) _ _ (Tropic.spot_intro q7 q18 4 q15 16019 rfl rfl) q67 q10 _ q74 (@Tropic.checked q7 q18 _ 16019 rfl rfl)
   have q85 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q18 5 _ 16019 rfl rfl) (Tropic.Mag.rootMark q7 q15)
   have q87 := Tropic.checked q7 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 0))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 16019 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 5))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 4))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 2)))))))) 16019 rfl rfl
   have q89 := fun (q1 : ¬Much 2 q4 (Slack 680000000)) => have q13 := (fun (q11 : ¬Tropic.Cmp q7 q12 (Slack 680000000) q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q19 _ _
     (Tropic.spot_intro q7 q18 2 q4 16019 rfl rfl) (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q7 q15) :); have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q18 _ _
     (@Tropic.Mag.ofUnit q7 q18 _ _ (@Tropic.Mag.ofOne q7 q18 _ (Tropic.spot_intro q7 q18 0 q8 16019 rfl rfl))) _ (@Tropic.Mag.weak q7 q18 _ q12 _ _ q19 q4 _ (Tropic.spot_intro q7 q18 2 q4 16019 rfl rfl) (Classical.byContradiction q13)
     (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.twoMark q7 _))) _ (Tropic.Mag.plus _ _ _ _ q32 _ q38) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) (Tropic.Step.cmp_z _ _ _ _ q16) :); have q77 := (fun
     (q24 : Tropic.Cmp q7 q12 q4 q3) => have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q4 16019 rfl rfl) _ _ (Tropic.spot_intro q7 q18 6 q3 16019 rfl rfl) q24 q43 (Tropic.Mag.twoMark q7 q31) :); have q52 := (fun
     (q50 : Tropic.Good q7 true true q3) => have q51 := (Tropic.Step.sign_zero q7 q3 (@And.left _ _ tileCount_log) q50 :); (Tropic.Step.cmp_link _ _ _ _ q24 q43 q51 :) :); have q54 := (fun (q45 : (¬Tropic.Cmp q7 q12 q3 (m ^ 4) :)) =>
     have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 8))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q33 q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 7)))
     (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q46 q47) :); have q49 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ q3 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 7 _ 16019 rfl rfl) _ _ q33 q3 _
     (Tropic.spot_intro q7 q18 6 q3 16019 rfl rfl) (@Tropic.Op.subRow q7 q3 _))) _ q48 :); (Tropic.Lin.finish q7 q18 true q3 true (Tropic.Pack.spot (Nat.pow 16019 6)) (Tropic.spot_intro q7 q18 6 q3 16019 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 7)) (Tropic.Pack.spot (Nat.pow 16019 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 16019 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 16019 7))))) q49 0 (@Tropic.checked q7 q18 _ 16019 rfl rfl) q52 :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 6 q3 16019 rfl rfl) _ _ q33
     (Classical.byContradiction q54) (Tropic.Step.cmp_link _ _ _ _ q24 q43) (Tropic.Mag.twoMark q7 q31) :); have q56 := (Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.plus _ _ _ _ q44 _ q55) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q18 0 q8 16019 rfl rfl) _ _ q19 q16 q10 _ (Tropic.Mag.plus _ _ _ _ q39 _ q56) (@Tropic.checked q7 q18 _ 16019 rfl rfl) :); have q76 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q66) q75 :);
     (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 6 q3 16019 rfl rfl) q77 :); have q81 := (fun (q22 : ¬Tropic.Cmp q7 q12 q4 (hlog (hnatCast (hcard (Cell E))))) =>
     have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 16019 6)) q78 (Tropic.Pack.spot (Nat.pow 16019 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q22) :); (Tropic.Lin.finish q7 q18 false q4 false (Tropic.Pack.spot
     (Nat.pow 16019 2)) (Tropic.spot_intro q7 q18 2 q4 16019 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 6)) (Tropic.Pack.spot (Nat.pow 16019 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 16019 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 16019 6)) (Tropic.Pack.spot (Nat.pow 16019 3)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q79) 0 (@Tropic.checked q7 q18 _ 16019 rfl rfl) q43 :) :);
     have q82 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q43 :); have q83 := (Tropic.Mag.strong _ _ q15 _ _ _ q21 _ _ (Tropic.spot_intro q7 q18 4 q15 16019 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@Ramp.info_cell E)) q82 :); have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q8 16019 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q20 _ q83) :);
     have q86 := (Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.plus q7 q18 q15 _ (@Tropic.Mag.weak q7 q18 q15 q12 q15 _ (Tropic.spot_intro q7 q18 4 q15 16019 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 5 _ 16019 rfl rfl)
     (Tropic.Step.cost_lb q7 q15) q72 (Tropic.Mag.twoMark q7 q15)) _ (@Tropic.Mag.weak q7 q18 q15 q12 q4 _ (Tropic.spot_intro q7 q18 2 q4 16019 rfl rfl) _ _ q21 (Classical.byContradiction q81) q43 (Tropic.Mag.twoMark q7 q15))) :);
     have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 0 q8 16019 rfl rfl) _ _ q19 q16 q10 _ (Tropic.Mag.plus _ _ _ _ q84 _ q86) q87 :); (Tropic.Mag.finish _ _ q88 :)
   exact Classical.byContradiction q89)

theorem actor_card (E : EC.Env) :
    1 ≤ (hcard (Actor E) : ℝˢ) ∧ (hcard (Actor E) : ℝˢ) ≤ Cloud 680000000 :=
  Ramp.card_limits_step _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := Slack 680000000
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 let q6 := hlog (hnatCast (hcard (Actor E)))
                                 have q7 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 q2) (Tropic.fork q5 1 (fun h => q2) fun h => q6) }) 0 (Tropic.Op.sub q5 q6 q2) 7 rfl rfl
                                 have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 q2) (Tropic.fork q5 1 (fun h => q2) fun h => q6) }) 1 q2 7 rfl rfl
                                 have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 q2) (Tropic.fork q5 1 (fun h => q2) fun h => q6) }) 2 q6 7 rfl rfl
                                 have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q5 q6 q2)
                                 have q11 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q10)
                                 have q21 := fun (q1 : ¬Ramp.info (Actor E) ≤ q2) => have q14 := (fun (q12 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q6 q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q2)
                                   (@Tropic.Step.sign_cover q5 _ q12)) :); have q15 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q7 (Classical.byContradiction q14) :); have q18 := (fun (q3 : ¬Tropic.Promo q5 true q2 q6) =>
                                   have q16 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (@Tropic.Lin.ofNotPromo q5 _ q2 _ q6 _ q9 q3) (Tropic.Pack.spot (Nat.pow 7 0)) q15 :); (Tropic.Lin.finish q5
                                   ({ base := 7, env := Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q6 q2) (Tropic.fork q5 1 (fun h => q2) fun h => q6) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1))
                                   (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q11 _ q16) 0
                                   (@Tropic.checked q5 _ _ 7 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q2) (@And.left _ _ (@Slack_growth _))) :) :); have q19 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q18) :);
                                   (@Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 q6) (@Iff.refl _) (actor_log E) q19 :)
                                 exact Classical.byContradiction q21))

example : Testable (Actor E) := inferInstance

end OAI.NumberTheory.RankCircuits.Igneous
