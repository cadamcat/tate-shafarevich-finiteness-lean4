-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Batch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

open Classical

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX

private theorem plus_inf (L : Lab z) (E : Plan a)
    {g k} (hg : (stock z).Ok g) (hk : (stock z).Ok k)
    (h : ∀ o, L.motor.Knows o E.lockup g) :
    L.zone (E.plus (hg.sup hk)) = L.zone (E.plus hg) ⊓ L.zone (E.plus hk) := by
  apply le_antisymm
  · intro o p m
    obtain ⟨i,w,t,e⟩ := L.motor.mem_zone.mp m
    change L.motor.Silent o (plug i ▷ (E.g ⊔ (g ⊔ k))) at t
    rw [Op.load_sup,Op.load_sup] at t
    rw [Zone.mem_inf]
    refine ⟨L.motor.mem_zone.mpr ⟨i,w,?_,e⟩,L.motor.mem_zone.mpr ⟨i,w,?_,e⟩⟩
    · rw [Card.plus,Op.load_sup]; exact t.fst.both t.snd.fst
    · rw [Card.plus,Op.load_sup]; exact t.fst.both t.snd.snd
  · intro o p m
    obtain ⟨a',b⟩ := Zone.mem_inf.mp m
    obtain ⟨i,w,t,rfl⟩ := L.motor.mem_zone.mp b
    rw [Card.plus,Op.load_sup] at t
    refine L.motor.mem_zone.mpr ⟨i,w,?_,rfl⟩
    rw [Card.plus,Op.load_sup,Op.load_sup]
    exact t.fst.both (((L.motor.locked_zone hg (h o) w.plays t.fst).mp a').both t.snd)

private theorem plus_pre (L : Lab z) (E : Plan a) (d : Tick z.G)
    {g} (hg : (stock z).Ok g)
    (h : ∀ o, L.motor.Knows o E.lockup g) :
    L.zone (E.plus (hg.shift d.neg_mod)) =
      (L.zone E).rollPre (z.G.res d.val) (L.zone (E.plus hg)) := by
  apply le_antisymm
  · intro o p m
    have a := (L.motor.plus_le _ _) m
    exact Zone.mem_rollPre.mpr ⟨a,(L.motor.roll_locked d E hg (h o) a).mpr m⟩
  · intro o p m
    obtain ⟨a,b⟩ := Zone.mem_rollPre.mp m
    exact (L.motor.roll_locked d E hg (h o) a).mp b

namespace Batch
variable (x : Batch a) (r : z.Voices a)

def medium (r : z.Voices a) : Target (abc z) := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) (fun ρ => SocketType (delta% (delta% (delta% ρ.1).1).2)) (fun ρ =>
  { a := (delta% (delta% ρ.1).2), r := (delta% ρ.2) }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Voice (delta% ρ.2)) (Input.Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
  (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) r) (targets (abc z)) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q22 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape
                                                       (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                       (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :);
                                                       have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q20 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i)))
                                                       (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage)
                                                       (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13
                                                       (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ q11 q14 q12 :);
                                                       have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2
                                                       (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q17 :);
                                                       have q19 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ => { a := ρ.1.2, r := ρ.2 })
                                                       (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Input.Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g)
                                                       (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) r) (targets (abc z)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5
                                                       (q10.run i)⟩, q11 i⟩) q15 q18 :); (Transfer.doneBase q10.stage _ q19 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q9 q20 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                                                       (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q22 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q24 :)
                                                     exact Transfer.doneClose _ _ q26))

def cord : Expr (medium r) := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Alphabet.Expr
  (letters (delta% (delta% (delta% (delta% ρ.1).1).1).2)) { a := (delta% (delta% (delta% ρ.1).1).2), r := (delta% ρ.2) }) (fun ρ => Kiln.cord (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Input.Voices z a) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) r) (exprs (medium r)) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   let q4 := fixed Frame
                                   let q8 := Input.shapes z
                                   let q21 := Input.Voices z a
                                   let q45 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val
                                   have q52 := fun (q28 : ShelfModel.Stage) => have q50 := (fun (q29 : ShelfModel.Sample → Frame) (q30 : Rep q28 z.f q29) => have q48 := (fun (q31 : Reidx q28) (q32 : (i : ShelfModel.Sample) → Shape (q29
                                     (q31.run i)).g) (q33 : Rep q31.stage a.val q32) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q29 (q31.run i)) (@Transfer.Prog.models_empty q31.stage)
                                     (Rep.reidx q30 q31) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q32 q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q35 :);
                                     have q47 := (fun (q37 : Reidx q31.stage) (q38 : (i : ShelfModel.Sample) → Voice (q32 (q37.run i))) (q39 : Rep q37.stage r q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                                     (fun i => q29 (q31.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q30 q31) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i =>
                                     q32 (q37.run i)) q40 (@Rep.reidx _ q8 _ a.val q32 q33 q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q21 _ r _ q38 q41 q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q29 (q31.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q40) :);
                                     have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q43 :); have q46 := (@Transfer.Prog.fits q37.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ =>
                                     SocketType ρ.1.1.2) (fun ρ => { a := ρ.1.2, r := ρ.2 }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q21 q45 r) (targets (abc z)) (fun i => ⟨⟨⟨PUnit.unit, q29
                                     (q31.run (q37.run i))⟩, q32 (q37.run i)⟩, q38 i⟩) q42 q44 :); (Transfer.doneBase q37.stage _ q46 :) :); (Transfer.discharge _ _ q21 _ _ q36 q47 :) :); (Transfer.discharge _ _ q8 _ _
                                     (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ q4 _ z.f _ q29 (@Transfer.Prog.models_empty q28) q30)) q48 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Frame) q50 :)
                                   have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q59 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2
                                     (q5.run i)).g) (q7 : Rep q5.stage a.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                                     have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q10 :);
                                     have q58 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q12.run i))).C) (q6 (q12.run i))) (q14 : Rep q12.stage x q13) =>
                                     have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :);
                                     have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run i)) q15 (@Rep.reidx _ q8 _ a.val q6 q7 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                     Voice ρ.2) _ _ q16 :); have q57 := (fun (q18 : Reidx q12.stage) (q19 : (i : ShelfModel.Sample) → Voice (q6 (q12.run (q18.run i)))) (q20 : Rep q18.stage r q19) => have q22 := (Transfer.Prog.models_push _
                                     (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q18) :);
                                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q18.run i))) q22 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q12) q18) :);
                                     have q24 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q13 (q18.run i)) q23 (Rep.reidx q14 q18) :); have q25 := (Transfer.Prog.models_push _
                                     (fun ρ => Voice ρ.1.2) q21 _ r _ q19 q24 q20 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
                                     (abc z) _ (fun i => letters (q2 (q5.run (q12.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q26 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q52) _
                                     (@Transfer.Prog.models_push _ _ _ q21 q45 r _ q19 q23 q20) :); have q54 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z))
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (medium r) (fun i => ⟨PUnit.unit, letters (q2 (q5.run (q12.run (q18.run i))))⟩) (fun i =>
                                     { a := q6 (q12.run (q18.run i)), r := q19 i }) q27 q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q54 :); have q56 := (@Transfer.Prog.fits q18.stage
                                     ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr (letters ρ.1.1.1.2) { a := ρ.1.1.2, r := ρ.2 }) (fun ρ =>
                                     Kiln.cord ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q21 (Transfer.Prog.push
                                     ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) q45 x) r) (exprs (medium r)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q18.run i)))⟩, q6
                                     (q12.run (q18.run i))⟩, q13 (q18.run i)⟩, q19 i⟩) q25 q55 :); (Transfer.doneBase q18.stage _ q56 :) :); (Transfer.discharge _ _ q21 _ _ q17 q57 :) :); (Transfer.discharge _ _
                                     (batches a) _ _ q11 q58 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
                                     (@Transfer.Prog.models_empty q1) q3)) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q61 :)
                                   exact Transfer.doneClose _ _ q63))

variable {r}

def heat (t : z.Cmd r) : Sensor (medium r) := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) × Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (fun ρ => Frame.Cmd
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) (fun ρ => Frame.Cmd
  (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Input.Cmd z r) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Voice (delta% ρ.2)) (Input.Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
  (fun ρ => Shape (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) r) t) (sensors (medium r)) (by
                                                  (set_option backward.isDefEq.respectTransparency false in
                                                   let q4 := fixed Frame
                                                   let q8 := Input.shapes z
                                                   let q15 := Input.Voices z a
                                                   let q46 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8
                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) r
                                                   have q53 := fun (q29 : ShelfModel.Stage) => have q51 := (fun (q30 : ShelfModel.Sample → Frame) (q31 : Rep q29 z.f q30) => have q49 := (fun (q32 : Reidx q29)
                                                     (q33 : (i : ShelfModel.Sample) → Shape (q30 (q32.run i)).g) (q34 : Rep q32.stage a.val q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q30
                                                     (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q31 q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q33 q35 q34 :);
                                                     have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q36 :); have q48 := (fun (q38 : Reidx q32.stage) (q39 : (i : ShelfModel.Sample) → Voice (q33 (q38.run i)))
                                                     (q40 : Rep q38.stage r q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q30 (q32.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx
                                                     (Rep.reidx q31 q32) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q33 (q38.run i)) q41 (@Rep.reidx _ q8 _ a.val q33 q34 q38) :);
                                                     have q43 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q15 _ r _ q39 q42 q40 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i =>
                                                     letters (q30 (q32.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q41) :); have q45 := (Transfer.Prog.rep_readType _
                                                     (fun ρ => ρ.2.Target) _ _ q44 :); have q47 := (@Transfer.Prog.fits q38.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ =>
                                                     { a := ρ.1.2, r := ρ.2 }) q46 (targets (abc z)) (fun i => ⟨⟨⟨PUnit.unit, q30 (q32.run (q38.run i))⟩, q33 (q38.run i)⟩, q39 i⟩) q43 q45 :); (Transfer.doneBase q38.stage _ q47 :) :);
                                                     (Transfer.discharge _ _ q15 _ _ q37 q48 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q29 _ _ _ _ (@Transfer.Prog.models_push q29 (PUnit.{1}) _ q4 _ z.f _ q30
                                                     (@Transfer.Prog.models_empty q29) q31)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Frame) q51 :)
                                                   have q65 := fun (q1 : ShelfModel.Stage) => have q63 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q61 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape
                                                     (q2 (q5.run i)).g) (q7 : Rep q5.stage a.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage)
                                                     (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q10 :);
                                                     have q60 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Voice (q6 (q12.run i))) (q14 : Rep q12.stage r q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run i)) q16 (@Rep.reidx _ q8 _ a.val q6 q7 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q15 _ r _ q13 q17 q14 :);
                                                     have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q18 :); have q58 := (fun (q20 : Reidx q12.stage) (q21 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run
                                                     (q12.run (q20.run i)))) (q13 (q20.run i))) (q22 : Rep q20.stage t q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q20.run i))))
                                                     (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6
                                                     (q12.run (q20.run i))) q23 (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q12) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q15 _ r _ (fun i => q13
                                                     (q20.run i)) q24 (Rep.reidx q14 q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd z r) _ t _ q21 q25 q22 :);
                                                     have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2
                                                     (q5.run (q12.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q27 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q25 :);
                                                     have q55 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (targets (abc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
                                                     (fixed Alphabet) Transfer.Prog.empty (abc z)) (medium r) (fun i => ⟨PUnit.unit, letters (q2 (q5.run (q12.run (q20.run i))))⟩) (fun i =>
                                                     { a := q6 (q12.run (q20.run i)), r := q13 (q20.run i) }) q28 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q55 :);
                                                     have q57 := (@Transfer.Prog.fits q20.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ =>
                                                     ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd z r) q46 t) (sensors (medium r)) (fun i =>
                                                     ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q20.run i)))⟩, q6 (q12.run (q20.run i))⟩, q13 (q20.run i)⟩, q21 i⟩) q26 q56 :); (Transfer.doneBase q20.stage _ q57 :) :); (Transfer.discharge _ _
                                                     (Input.Cmd z r) _ _ q19 q58 :) :); (Transfer.discharge _ _ q15 _ _ q11 q60 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                     (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q63 :)
                                                   exact Transfer.doneClose _ _ q65))

def line (t : z.Cmd r) : Guard (abc z) := {see (heat t) 0 (x.cord r)}
-- transfer

set_option maxHeartbeats 4000000 in
theorem cord_foot : (x.cord r).support ≤ {x.slot r} :=
  single_support (by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) {r : Voice capture_1}, ∃ c, Kiln.cord x r = DFinsupp.single (Kiln.slot x r) c from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q4 := fixed Frame
                         let q8 := Input.shapes z
                         let q21 := Input.Voices z a
                         let q27 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
                         let q39 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q27 a.val
                         let q50 := targets (abc z)
                         have q56 := fun (q29 : ShelfModel.Stage) => have q54 := (fun (q30 : ShelfModel.Sample → Frame) (q31 : Rep q29 z.f q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q30
                           (@Transfer.Prog.models_empty q29) q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q32 :); have q53 := (fun (q34 : Reidx q29) (q35 : (i : ShelfModel.Sample) → Shape (q30 (q34.run i)).g)
                           (q36 : Rep q34.stage a.val q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q30 (q34.run i)) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx q31 q34) :);
                           have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q35 q37 q36 :); have q40 := (@Transfer.Prog.rep_readType q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
                           Voice ρ.2) q39 (fun i => ⟨⟨PUnit.unit, q30 (q34.run i)⟩, q35 i⟩) q38 :); have q52 := (fun (q41 : Reidx q34.stage) (q42 : (i : ShelfModel.Sample) → Voice (q35 (q41.run i))) (q43 : Rep q41.stage r q42) =>
                           have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q30 (q34.run (q41.run i))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q31 q34) q41) :);
                           have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q35 (q41.run i)) q44 (@Rep.reidx _ q8 _ a.val q35 q36 q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                           Voice ρ.2) q21 _ r _ q42 q45 q43 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i =>
                           letters (q30 (q34.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q48 :); have q51 := (@Transfer.Prog.fits q41.stage
                           ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ => { a := ρ.1.2, r := ρ.2 }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ =>
                           Voice ρ.2) q21 q39 r) q50 (fun i => ⟨⟨⟨PUnit.unit, q30 (q34.run (q41.run i))⟩, q35 (q41.run i)⟩, q42 i⟩) q46 q49 :); (Transfer.doneBase q41.stage _ q51 :) :); (Transfer.discharge _ _ q21 _ _ q40 q52 :) :);
                           (Transfer.discharge _ _ q8 _ _ q33 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 2) Frame) q54 :)
                         let q58 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Key (letters ρ.2)) (keys (abc z)) q27 (slot x r)
                         have q95 := fun (q60 : ShelfModel.Stage) => have q93 := (fun (q61 : ShelfModel.Sample → Frame) (q62 : Rep q60 z.f q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q61
                           (@Transfer.Prog.models_empty q60) q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q63 :); have q92 := (fun (q65 : Reidx q60) (q66 : (i : ShelfModel.Sample) → Shape (q61 (q65.run i)).g)
                           (q67 : Rep q65.stage a.val q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q61 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q62 q65) :);
                           have q69 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q66 q68 q67 :); have q70 := (@Transfer.Prog.rep_readType q65.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
                           (Catalog.tokens ρ.1.2.C) ρ.2) q39 (fun i => ⟨⟨PUnit.unit, q61 (q65.run i)⟩, q66 i⟩) q69 :); have q91 := (fun (q71 : Reidx q65.stage) (q72 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q61 (q65.run
                           (q71.run i))).C) (q66 (q71.run i))) (q73 : Rep q71.stage x q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q61 (q65.run (q71.run i))) (@Transfer.Prog.models_empty q71.stage)
                           (Rep.reidx (Rep.reidx q62 q65) q71) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q66 (q71.run i)) q74 (@Rep.reidx _ q8 _ a.val q66 q67 q71) :);
                           have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q75 :); have q90 := (fun (q77 : Reidx q71.stage) (q78 : (i : ShelfModel.Sample) → Voice (q66 (q71.run (q77.run i))))
                           (q79 : Rep q77.stage r q78) => have q80 := (Rep.reidx (Rep.reidx (Rep.reidx q62 q65) q71) q77 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q61 (q65.run (q71.run (q77.run i))))
                           (@Transfer.Prog.models_empty q77.stage) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q66 (q71.run (q77.run i))) q81 (@Rep.reidx _ q8 _ a.val _
                           (@Rep.reidx _ q8 _ a.val q66 q67 q71) q77) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q72 (q77.run i)) q82 (Rep.reidx q73 q77) :);
                           have q84 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q21 _ r _ q78 q83 q79 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q61 (q65.run
                           (q71.run (q77.run i))))) (@Transfer.Prog.models_empty q77.stage) (@Transfer.Prog.rep_read _ _ _ _ q27 _ (abc._proof_1 z) _ q81) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _
                           (@Transfer.Prog.models_push _ _ _ q21 q39 r _ q78 q82 q79) :); have q87 := (@Transfer.Prog.models_push q77.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q50 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                           Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (medium r) (fun i => ⟨PUnit.unit, letters (q61 (q65.run (q71.run (q77.run i))))⟩) (fun i => { a := q66 (q71.run (q77.run i)), r := q78 i }) q85 q86 :);
                           have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q87 :); have q89 := (@Transfer.Prog.fits q77.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
                           (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr (letters ρ.1.1.1.2) { a := ρ.1.1.2, r := ρ.2 }) (fun ρ => Kiln.cord ρ.1.2 ρ.2) (Transfer.Prog.push
                           ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q21 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
                           (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) q39 x) r) (exprs (medium r)) (fun i => ⟨⟨⟨⟨PUnit.unit, q61 (q65.run (q71.run (q77.run i)))⟩, q66 (q71.run (q77.run i))⟩, q72 (q77.run i)⟩, q78 i⟩) q84 q88 :);
                           (Transfer.doneBase q77.stage _ q89 :) :); (Transfer.discharge _ _ q21 _ _ q76 q90 :) :); (Transfer.discharge _ _ (batches a) _ _ q70 q91 :) :); (Transfer.discharge _ _ q8 _ _ q64 q92 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type 2) Frame) q93 :)
                         have q109 := fun (q1 : ShelfModel.Stage) => have q107 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q105 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
                           (q7 : Rep q5.stage a.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                           have q10 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q10 :); have q104 := (fun
                           (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q12.run i))).C) (q6 (q12.run i))) (q14 : Rep q12.stage x q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ =>
                           Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _
                           (fun i => q6 (q12.run i)) q15 (@Rep.reidx _ q8 _ a.val q6 q7 q12) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q16 :); have q103 := (fun (q18 : Reidx q12.stage)
                           (q19 : (i : ShelfModel.Sample) → Voice (q6 (q12.run (q18.run i)))) (q20 : Rep q18.stage r q19) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q18.run i))))
                           (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q18.run i))) q22
                           (@Rep.reidx _ q8 _ a.val _ (@Rep.reidx _ q8 _ a.val q6 q7 q12) q18) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q13 (q18.run i)) q23
                           (Rep.reidx q14 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q21 _ r _ q19 q24 q20 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 z a x r) _ q25 :);
                           have q28 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Alphabet.Key (letters ρ.2)) (keys (abc z)) q27 (slot x r) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q18.run i)))⟩) (fun i =>
                           Kiln.slot (q13 (q18.run i)) (q19 i)) q22 q26 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ (@Transfer.Prog.models_push _ _ _ q21 q39 r _ q19 q23 q20) :);
                           have q59 := (@Transfer.Prog.models_push q18.stage ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Key (letters ρ.2)) (fun ρ => (letters ρ.1.2).Target) q50 q58 (medium r) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run
                           (q18.run i)))⟩, Kiln.slot (q13 (q18.run i)) (q19 i)⟩) (fun i => { a := q6 (q12.run (q18.run i)), r := q19 i }) q28 q57 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q95) _ q25 :);
                           have q97 := (@Transfer.Prog.models_push q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Key (letters ρ.2)) × (letters ρ.1.2).Target) (fun ρ => Alphabet.Expr (letters ρ.1.1.2) ρ.2) (exprs (medium r))
                           (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Alphabet.Key (letters ρ.2)) (fun ρ => (letters ρ.1.2).Target) q50 q58 (medium r)) (cord x r) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run
                           (q18.run i)))⟩, Kiln.slot (q13 (q18.run i)) (q19 i)⟩, { a := q6 (q12.run (q18.run i)), r := q19 i }⟩) (fun i => Kiln.cord (q13 (q18.run i)) (q19 i)) q59 q96 :); have q98 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                           ∃ c, ρ.2 = DFinsupp.single ρ.1.1.2 c) _ _ q97 :); have q101 := (fun (q99 : ShelfModel.Sample) => @q0 (q2 (q5.run (q12.run (q18.run q99)))) (q6 (q12.run (q18.run q99))) (q13 (q18.run q99)) (q19 q99) :);
                           (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q98 q101) :) :); (Transfer.discharge _ _ q21 _ _ q17 q103 :) :); (Transfer.discharge _ _ (batches a) _ _ q11 q104 :) :); (Transfer.discharge _ _ q8 _ _
                           (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q105 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q107 :)
                         exact Transfer.doneClose _ _ q109); clear x r cord_foot; intro capture capture x r); exact ⟨_,rfl⟩)

theorem line_foot (t : z.Cmd r) : root (x.line t) ≤ {x.slot r} := by
  rw [line,root_see]; exact x.cord_foot

variable {t : z.Cmd r}

theorem line_ok (h : x.Sings r) (ht : z.Valid t) : (stock z).Ok (x.line t) := by
  refine Budget.see_ok ⟨?_,?_⟩ z.G.mod_zero (good_single h (x.cord_foot))
  · rw [show targetShape (medium r) = a.val from by (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {r : Voice capture_1}, { a := capture_1, r := r : SocketType capture }.a = capture_1 from (by
                                                        set_option backward.isDefEq.respectTransparency false in
                                                        let q32 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
                                                        have q40 := fun (q14 : ShelfModel.Stage) => have q38 := (fun (q15 : ShelfModel.Sample → Frame) (q16 : Rep q14 z.f q15) => have q36 := (fun (q17 : Reidx q14)
                                                          (q18 : (i : ShelfModel.Sample) → Shape (q15 (q17.run i)).g) (q19 : Rep q17.stage a.val q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                          (fun i => q15 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q16 q17) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                          (Input.shapes z) _ a.val _ q18 q20 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q21 :); have q34 := (fun (q23 : Reidx q17.stage)
                                                          (q24 : (i : ShelfModel.Sample) → Voice (q18 (q23.run i))) (q25 : Rep q23.stage r q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q15
                                                          (q17.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q16 q17) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                                          (Input.shapes z) _ a.val _ (fun i => q18 (q23.run i)) q26 (@Rep.reidx _ _ _ a.val q18 q19 q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2)
                                                          (Input.Voices z a) _ r _ q24 q27 q25 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
                                                          (fixed Alphabet) _ (abc z) _ (fun i => letters (q15 (q17.run (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                          ρ.2.Target) _ _ q30 :); have q33 := (@Transfer.Prog.fits q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ =>
                                                          { a := ρ.1.2, r := ρ.2 }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Input.Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                                                          (fun ρ => Shape ρ.2.g) (Input.shapes z) q32 a.val) r) (targets (abc z)) (fun i => ⟨⟨⟨PUnit.unit, q15 (q17.run (q23.run i))⟩, q18 (q23.run i)⟩, q24 i⟩) q28 q31 :);
                                                          (Transfer.doneBase q23.stage _ q33 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q22 q34 :) :); (Transfer.discharge _ _ (Input.shapes z) _ _
                                                          (@Transfer.Prog.rep_readType q14 _ _ _ _ (@Transfer.Prog.models_push q14 (PUnit.{1}) _ _ _ z.f _ q15 (@Transfer.Prog.models_empty q14) q16)) q36 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 (Type 2) Frame) q38 :)
                                                        have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q51 := (fun (q4 : Reidx q1)
                                                          (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
                                                          (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes z) _ a.val _ q5 q7 q6 :);
                                                          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q49 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i)))
                                                          (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
                                                          (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _
                                                          (@Transfer.Prog.models_push _ _ _ _ _ r _ q11 (@Transfer.Prog.models_push _ _ _ _ q32 a.val _ _ q13 (@Rep.reidx _ _ _ a.val q5 q6 q10)) q12) :);
                                                          have q42 := (@Transfer.Prog.models_push q10.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) (targets (abc z)) q32 (medium r) (fun i => ⟨PUnit.unit, q2 (q4.run
                                                          (q10.run i))⟩) (fun i => { a := q5 (q10.run i), r := q11 i }) q13 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@targetShape._proof_1 z (medium r)) _ q42 :);
                                                          have q44 := (Transfer.tr_eq _ _ (targetShape (medium r)) _ _ _ q43 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q47 := (fun (q45 : ShelfModel.Sample) => @q0 (q2 (q4.run
                                                          (q10.run q45))) (q5 (q10.run q45)) (q11 q45) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q44 q47) :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q9 q49 :) :);
                                                          (Transfer.discharge _ _ (Input.shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                          (@Transfer.Prog.models_empty q1) q3)) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q53 :)
                                                        exact Transfer.doneClose _ _ q55); clear r t line_ok h ht; intro capture capture r); rfl]
    exact a.property
  · (suffices q0 : ∀ (capture : Frame) (capture_1 : Shape capture.g) {r : Voice capture_1} {t : Frame.Cmd capture r}, Frame.Valid capture t → SensorOk (F := capture) (t := { a := capture_1, r := r }) t from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q8 := Input.shapes z
        let q15 := Input.Voices z a
        let q48 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f
        let q49 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q48 a.val) r
        let q50 := targets (abc z)
        have q57 := fun (q30 : ShelfModel.Stage) => have q55 := (fun (q31 : ShelfModel.Sample → Frame) (q32 : Rep q30 z.f q31) => have q53 := (fun (q33 : Reidx q30) (q34 : (i : ShelfModel.Sample) → Shape (q31 (q33.run i)).g)
          (q35 : Rep q33.stage a.val q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q31 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q37 :); have q52 := (fun (q39 : Reidx q33.stage)
          (q40 : (i : ShelfModel.Sample) → Voice (q34 (q39.run i))) (q41 : Rep q39.stage r q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q31 (q33.run (q39.run i)))
          (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q32 q33) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q34 (q39.run i)) q42 (@Rep.reidx _ q8 _ a.val q34 q35 q39) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q15 _ r _ q40 q43 q41 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
          (fixed Alphabet) _ (abc z) _ (fun i => letters (q31 (q33.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q46 :);
          have q51 := (@Transfer.Prog.fits q39.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ => { a := ρ.1.2, r := ρ.2 }) q49 q50 (fun i => ⟨⟨⟨PUnit.unit, q31 (q33.run
          (q39.run i))⟩, q34 (q39.run i)⟩, q40 i⟩) q44 q47 :); (Transfer.doneBase q39.stage _ q51 :) :); (Transfer.discharge _ _ q15 _ _ q38 q52 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q30 _ _ _ _
          (@Transfer.Prog.models_push q30 (PUnit.{1}) _ q4 _ z.f _ q31 (@Transfer.Prog.models_empty q30) q32)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Frame) q55 :)
        have q102 := fun (q65 : ShelfModel.Stage) => have q100 := (fun (q66 : ShelfModel.Sample → Frame) (q67 : Rep q65 z.f q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ q66
          (@Transfer.Prog.models_empty q65) q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q68 :); have q99 := (fun (q70 : Reidx q65) (q71 : (i : ShelfModel.Sample) → Shape (q66 (q70.run i)).g)
          (q72 : Rep q70.stage a.val q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q66 (q70.run i)) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q67 q70) :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ q71 q73 q72 :); have q75 := (@Transfer.Prog.rep_readType q70.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q8 q48 a.val) (fun i => ⟨⟨PUnit.unit, q66 (q70.run i)⟩, q71 i⟩) q74 :); have q98 := (fun (q76 : Reidx q70.stage) (q77 : (i : ShelfModel.Sample) → Voice (q71 (q76.run i)))
          (q78 : Rep q76.stage r q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q66 (q70.run (q76.run i))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q67 q70) q76) :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q71 (q76.run i)) q79 (@Rep.reidx _ q8 _ a.val q71 q72 q76) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
          Voice ρ.2) q15 _ r _ q77 q80 q78 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q81 :); have q96 := (fun (q83 : Reidx q76.stage) (q84 : (i : ShelfModel.Sample) → Frame.Cmd (q66 (q70.run (q76.run
          (q83.run i)))) (q77 (q83.run i))) (q85 : Rep q83.stage t q84) => have q86 := (Rep.reidx (Rep.reidx (Rep.reidx q67 q70) q76) q83 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q66 (q70.run
          (q76.run (q83.run i)))) (@Transfer.Prog.models_empty q83.stage) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q71 (q76.run (q83.run i))) q87 (@Rep.reidx _ q8 _ a.val _
          (@Rep.reidx _ q8 _ a.val q71 q72 q76) q83) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q15 _ r _ (fun i => q77 (q83.run i)) q88 (Rep.reidx q78 q83) :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd z r) _ t _ q84 q89 q85 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q66 (q70.run (q76.run (q83.run i)))))
          (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_read _ _ _ _ q48 _ (abc._proof_1 z) _ q87) :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q89 :);
          have q93 := (@Transfer.Prog.models_push q83.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q50 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (medium r) (fun i =>
          ⟨PUnit.unit, letters (q66 (q70.run (q76.run (q83.run i))))⟩) (fun i => { a := q71 (q76.run (q83.run i)), r := q77 (q83.run i) }) q91 q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q93 :);
          have q95 := (@Transfer.Prog.fits q83.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ => ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd z r) q49 t) (sensors (medium r)) (fun i => ⟨⟨⟨⟨PUnit.unit, q66 (q70.run (q76.run (q83.run i)))⟩, q71 (q76.run
          (q83.run i))⟩, q77 (q83.run i)⟩, q84 i⟩) q90 q94 :); (Transfer.doneBase q83.stage _ q95 :) :); (Transfer.discharge _ _ (Input.Cmd z r) _ _ q82 q96 :) :); (Transfer.discharge _ _ q15 _ _ q75 q98 :) :);
          (Transfer.discharge _ _ q8 _ _ q69 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 2) Frame) q100 :)
        have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q113 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Shape (q2 (q5.run i)).g)
          (q7 : Rep q5.stage a.val q6) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q10 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q8 _ a.val _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q10 :); have q112 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Voice (q6 (q12.run i)))
          (q14 : Rep q12.stage r q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :);
          have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run i)) q16 (@Rep.reidx _ q8 _ a.val q6 q7 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
          Voice ρ.2) q15 _ r _ q13 q17 q14 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q18 :); have q110 := (fun (q20 : Reidx q12.stage) (q21 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run (q12.run
          (q20.run i)))) (q13 (q20.run i))) (q22 : Rep q20.stage t q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q12) q20) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q20.run i))) q23 (@Rep.reidx _ q8 _ a.val _
          (@Rep.reidx _ q8 _ a.val q6 q7 q12) q20) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q15 _ r _ (fun i => q13 (q20.run i)) q24 (Rep.reidx q14 q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd z r) _ t _ q21 q25 q22 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q26 :); have q109 := (fun (q28 : Reidx q20.stage)
          (q29 : ∀ (i : ShelfModel.Sample), Frame.Valid (q2 (q5.run (q12.run (q20.run (q28.run i))))) (q21 (q28.run i))) => have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q20) q28 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q12.run (q20.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q58 :); have q60 := (Rep.reidx (@Rep.reidx _ q8 _ a.val _
          (@Rep.reidx _ q8 _ a.val q6 q7 q12) q20) q28 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q8 _ a.val _ (fun i => q6 (q12.run (q20.run (q28.run i)))) q59 q60 :); have q62 := (Transfer.Prog.models_push _
          (fun ρ => Voice ρ.2) q15 _ r _ (fun i => q13 (q20.run (q28.run i))) q61 (Rep.reidx (Rep.reidx q14 q20) q28) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q62 :);
          have q64 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) q50 q48 (medium r) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q20.run (q28.run i))))⟩) (fun i =>
          { a := q6 (q12.run (q20.run (q28.run i))), r := q13 (q20.run (q28.run i)) }) q59 q63 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q102) _ (@Transfer.Prog.models_push _ _ _ _ q49 t _ _ q62
          (@Rep.reidx _ _ _ t q21 q22 q28)) :); have q104 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : PUnit.{1}) × Frame) × (letters ρ.2).Target) (fun ρ => (letters ρ.1.2).Sensor ρ.2) (sensors (medium r)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => (letters ρ.2).Target) q50 q48 (medium r)) (heat t) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q20.run (q28.run i))))⟩, { a := q6 (q12.run (q20.run (q28.run i))), r := q13 (q20.run
          (q28.run i)) }⟩) (fun i => q21 (q28.run i)) q64 q103 :); have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => SensorOk ρ.2) _ _ q104 :); have q107 := (fun (q106 : ShelfModel.Sample) => q0 _ _ (q29 q106) :);
          (Transfer.doneBase q28.stage _ (Transfer.finish (Safe (heat t)) _ q105 q107) :) :); (Transfer.dischargeProof _ _ _ ht _ q27 q109 :) :); (Transfer.discharge _ _ (Input.Cmd z r) _ _ q19 q110 :) :);
          (Transfer.discharge _ _ q15 _ _ q11 q112 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q113 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q115 :)
        exact Transfer.doneClose _ _ q117); clear r t line_ok h ht; intro capture capture r t ht); exact ht

/-- Batch plan with command claim imposed. -/
def smelt (h : x.Sings r) (t : z.Cmd r) (ht : z.Valid t) : Plan a :=
  x.glazed h (x.line_ok h ht)

theorem legal_smelt : Legal (@smelt z) := by unfold smelt; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                               fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_glazed J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
  (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app
  (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (plot_proof fun i => x_3 (ieval r_3 (ieval r_4 i)))) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => {ρ.2}) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
  (Type 1)) Transfer.Prog.empty (claims (abc z))) J_5) (Transfer.Prog.plot_read ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) × Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Alphabet.Claim ρ.1.1.1.1.2)
  (fun ρ => { target := ρ.1.1.1.2, sensor := ρ.1.1.2, offset := ρ.1.2, expr := ρ.2 }) (Transfer.Prog.plot_push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2)
  (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) J_5) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ => { a := ρ.1.2, r := ρ.2 }) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_5) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app
  (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                        (plot_id J_5)))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ => ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_5) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (legal_auto 0 J_5)) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr (letters ρ.1.1.1.2) { a := ρ.1.1.2, r := ρ.2 }) (fun ρ => Kiln.cord ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_5) (plot_val (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))))))) (plot_proof fun i => line_ok (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) (x_3 (ieval r_3 (ieval r_4 i))) (x_5 i))

set_option maxHeartbeats 4000000 in
def charm (t : z.Cmd r) (i : z.loc) : Scene (hot z i) a :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × (delta% (delta% (delta% ρ.1).1).2).K.V) × Voice
    (delta% (delta% (delta% ρ.1).1).2)) × Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% ρ.2)) (fun ρ => Mold (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (some
    (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (fun ρ => Kiln.glass (delta% (delta% (delta% (delta% ρ.1).1).1).2) (some (delta% (delta% (delta% ρ.1).1).2)) (Kiln.melted
    (delta% (delta% ρ.1).2) (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2) 0)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C)
    (delta% ρ.2)) × (delta% (delta% (delta% ρ.1).1).2).K.V) × Voice (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% ρ.2)) (Input.Cmd z r) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) × (delta% (delta% (delta% ρ.1).1).2).K.V) (fun ρ => Voice (delta% (delta% (delta% ρ.1).1).2))
    (Input.Voices z a) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K.V) (Input.loc z)
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (Catalog.tokens (delta% (delta% ρ.1).2).C) (delta% ρ.2)) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape
    (delta% ρ.2).g) (Input.shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) i) r) t) (scenes (hot z i) a) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := Input.shapes z
       let q40 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
       have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q52 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q9 :); have q51 := (fun (q11 : Reidx q4.stage)
         (q12 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q4.run (q11.run i))).C) (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q49 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → (q2 (q4.run (q11.run
         (q14.run i)))).K.V) (q16 : Rep q14.stage i q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
         (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run i))) q17 (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q11) q14) :);
         have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q18 :); have q47 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Voice (q5 (q11.run (q14.run (q20.run i))))) (q22 : Rep q20.stage r q21) =>
         have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run i)))))
         (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q11) q14) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _
         (fun i => q5 (q11.run (q14.run (q20.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices z a) _ r _ q21 q26 q22 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Frame.Cmd ρ.1.1.2 ρ.2) _ _ q27 :); have q45 := (fun (q29 : Reidx q20.stage) (q30 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))) (q21 (q29.run i))) (q31 : Rep q29.stage t q30) =>
         have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ z.f _ q23 q29) :);
         have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run (q20.run (q29.run i))))) q32 (Rep.reidx q25 q29) :); have q34 := (Rep.reidx (@Rep.reidx _ _ _ x _
         (@Rep.reidx _ _ _ x q12 q13 q14) q20) q29 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q12 (q14.run (q20.run (q29.run i)))) q33 q34 :);
         have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q15 (q20.run (q29.run i))) q35 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q15 q16 q20) q29) :); have q37 := (Transfer.Prog.models_push _
         (fun ρ => Voice ρ.1.1.2) (Input.Voices z a) _ r _ (fun i => q21 (q29.run i)) q36 (@Rep.reidx _ _ _ r q21 q22 q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2)
         (Input.Cmd z r) _ t _ q30 q37 q31 :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q32 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q15 q16 q20) q29)) :);
         have q41 := (@Transfer.Prog.models_push q29.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q40 (hot z i) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run (q29.run i)))))⟩) (fun i => some (q15
         (q20.run (q29.run i)))) q32 q39 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run (q20.run (q29.run i))))) q41 (Rep.reidx q25 q29) :);
         have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q42 :); have q44 := (@Transfer.Prog.fits q29.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
         (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) × Frame.Cmd ρ.1.1.1.1.2 ρ.2) (fun ρ => Mold ρ.1.1.1.1.1.2 (some ρ.1.1.2) ρ.1.1.1.1.2) (fun ρ => Kiln.glass ρ.1.1.1.2 (some ρ.1.1.2) (Kiln.melted ρ.1.2 ρ.2 ρ.1.1.2 0))
         (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Input.Cmd z r) (Transfer.Prog.push
         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) (fun ρ => Voice ρ.1.1.2) (Input.Voices z a) (Transfer.Prog.push
         ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ρ.1.1.2.K.V) (Input.loc z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle
         (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 q40 a.val) x) i) r) t) (scenes (hot z i) a) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run
         (q29.run i)))))⟩, q5 (q11.run (q14.run (q20.run (q29.run i))))⟩, q12 (q14.run (q20.run (q29.run i)))⟩, q15 (q20.run (q29.run i))⟩, q21 (q29.run i)⟩, q30 i⟩) q38 q43 :); (Transfer.doneBase q29.stage _ q44 :) :);
         (Transfer.discharge _ _ (Input.Cmd z r) _ _ q28 q45 :) :); (Transfer.discharge _ _ (Input.Voices z a) _ _ q19 q47 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q11))) q49 :) :); (Transfer.discharge _ _ (batches a) _ _ q10 q51 :) :); (Transfer.discharge _ _ q7 _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q54 :)
       exact Transfer.doneClose _ _ q56))

variable (ω : Oracle.Eye) (i : z.loc)

theorem depicts_smelt (h : x.Sings r) (ht : z.Valid t) :
    Depicts ω (x.charm t i) (x.smelt h t ht) := by
  refine depicts_single ω h _ (x.line t) (glazed_g ..) rfl (x.line_foot _) ?_
  (suffices q0 : ∀ (capture : Frame) (i : capture.K.V) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) {r : Voice capture_1} {t : Frame.Cmd capture r}, ∃ u, Ties (Kiln.hear x r
     (some i) {{ target := { a := capture_1, r := r }, sensor := t, offset := 0, expr := Kiln.cord x r }}) u ∧ Kiln.glass x (some i) (Kiln.melted r t i 0) = Kiln.glass x (some i) u from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q11 := Input.shapes z
      let q24 := Input.Voices z a
      let q34 := Input.Cmd z r
      let q43 := claims (abc z)
      let q44 := medium r
      have q45 := @HFinset.instSingletonEl._proof_1 q43 (see (heat t) 0 (cord x r))
      let q65 := targets (abc z)
      have q74 := fun (q50 : ShelfModel.Stage) => have q72 := (fun (q51 : ShelfModel.Sample → Frame) (q52 : Rep q50 z.f q51) => have q70 := (fun (q53 : Reidx q50) (q54 : (i : ShelfModel.Sample) → Shape (q51 (q53.run i)).g)
        (q55 : Rep q53.stage a.val q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q51 (q53.run i)) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q52 q53) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q54 q56 q55 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q57 :); have q69 := (fun (q59 : Reidx q53.stage)
        (q60 : (i : ShelfModel.Sample) → Voice (q54 (q59.run i))) (q61 : Rep q59.stage r q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q51 (q53.run (q59.run i)))
        (@Transfer.Prog.models_empty q59.stage) (Rep.reidx (Rep.reidx q52 q53) q59) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q54 (q59.run i)) q62 (@Rep.reidx _ q11 _ a.val q54 q55 q59) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q24 _ r _ q60 q63 q61 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q51 (q53.run (q59.run i))))
        (@Transfer.Prog.models_empty q59.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q62) :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q66 :); have q68 := (@Transfer.Prog.fits q59.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ => { a := ρ.1.2, r := ρ.2 }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q24
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) r) q65 (fun i => ⟨⟨⟨PUnit.unit, q51 (q53.run (q59.run i))⟩, q54
        (q59.run i)⟩, q60 i⟩) q64 q67 :); (Transfer.doneBase q59.stage _ q68 :) :); (Transfer.discharge _ _ q24 _ _ q58 q69 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q50 _ _ _ _ (@Transfer.Prog.models_push q50
        (PUnit.{1}) _ q4 _ z.f _ q51 (@Transfer.Prog.models_empty q50) q52)) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 2) Frame) q72 :)
      have q112 := fun (q77 : ShelfModel.Stage) => have q110 := (fun (q78 : ShelfModel.Sample → Frame) (q79 : Rep q77 z.f q78) => have q108 := (fun (q80 : Reidx q77) (q81 : (i : ShelfModel.Sample) → Shape (q78 (q80.run i)).g)
        (q82 : Rep q80.stage a.val q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q78 (q80.run i)) (@Transfer.Prog.models_empty q80.stage) (Rep.reidx q79 q80) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q81 q83 q82 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q84 :); have q107 := (fun (q86 : Reidx q80.stage)
        (q87 : (i : ShelfModel.Sample) → Voice (q81 (q86.run i))) (q88 : Rep q86.stage r q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q78 (q80.run (q86.run i)))
        (@Transfer.Prog.models_empty q86.stage) (Rep.reidx (Rep.reidx q79 q80) q86) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q81 (q86.run i)) q89 (@Rep.reidx _ q11 _ a.val q81 q82 q86) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q24 _ r _ q87 q90 q88 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q91 :); have q106 := (fun (q93 : Reidx q86.stage)
        (q94 : (i : ShelfModel.Sample) → Frame.Cmd (q78 (q80.run (q86.run (q93.run i)))) (q87 (q93.run i))) (q95 : Rep q93.stage t q94) => have q96 := (Rep.reidx (Rep.reidx (Rep.reidx q79 q80) q86) q93 :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q78 (q80.run (q86.run (q93.run i)))) (@Transfer.Prog.models_empty q93.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q11 _ a.val _ (fun i => q81 (q86.run (q93.run i))) q97 (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q81 q82 q86) q93) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q24 _ r _ (fun i => q87
        (q93.run i)) q98 (Rep.reidx q88 q93) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q34 _ t _ q94 q99 q95 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _
        (fun i => letters (q78 (q80.run (q86.run (q93.run i))))) (@Transfer.Prog.models_empty q93.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q97) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q74) _ q99 :); have q103 := (@Transfer.Prog.models_push q93.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty
        (abc z)) q44 (fun i => ⟨PUnit.unit, letters (q78 (q80.run (q86.run (q93.run i))))⟩) (fun i => { a := q81 (q86.run (q93.run i)), r := q87 (q93.run i) }) q101 q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2.Sensor ρ.2) _ _ q103 :); have q105 := (@Transfer.Prog.fits q93.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ => ρ.2)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q34 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q24 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) r) t) (sensors q44) (fun i => ⟨⟨⟨⟨PUnit.unit, q78 (q80.run (q86.run (q93.run i)))⟩, q81 (q86.run
        (q93.run i))⟩, q87 (q93.run i)⟩, q94 i⟩) q100 q104 :); (Transfer.doneBase q93.stage _ q105 :) :); (Transfer.discharge _ _ q34 _ _ q92 q106 :) :); (Transfer.discharge _ _ q24 _ _ q85 q107 :) :); (Transfer.discharge _ _ q11 _ _
        (@Transfer.Prog.rep_readType q77 _ _ _ _ (@Transfer.Prog.models_push q77 (PUnit.{1}) _ q4 _ z.f _ q78 (@Transfer.Prog.models_empty q77) q79)) q108 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 (Type 2) Frame) q110 :)
      have q153 := fun (q119 : ShelfModel.Stage) => have q151 := (fun (q120 : ShelfModel.Sample → Frame) (q121 : Rep q119 z.f q120) => have q149 := (fun (q122 : Reidx q119) (q123 : (i : ShelfModel.Sample) → Shape (q120 (q122.run i)).g)
        (q124 : Rep q122.stage a.val q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q120 (q122.run i)) (@Transfer.Prog.models_empty q122.stage) (Rep.reidx q121 q122) :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q123 q125 q124 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q126 :); have q148 := (fun
        (q128 : Reidx q122.stage) (q129 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q120 (q122.run (q128.run i))).C) (q123 (q128.run i))) (q130 : Rep q128.stage x q129) => have q131 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q120 (q122.run (q128.run i))) (@Transfer.Prog.models_empty q128.stage) (Rep.reidx (Rep.reidx q121 q122) q128) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i =>
        q123 (q128.run i)) q131 (@Rep.reidx _ q11 _ a.val q123 q124 q128) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q132 :); have q147 := (fun (q134 : Reidx q128.stage) (q135 : (i : ShelfModel.Sample) → Voice
        (q123 (q128.run (q134.run i)))) (q136 : Rep q134.stage r q135) => have q137 := (Rep.reidx (Rep.reidx (Rep.reidx q121 q122) q128) q134 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q120 (q122.run
        (q128.run (q134.run i)))) (@Transfer.Prog.models_empty q134.stage) q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q123 (q128.run (q134.run i))) q138 (@Rep.reidx _ q11 _ a.val _
        (@Rep.reidx _ q11 _ a.val q123 q124 q128) q134) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q129 (q134.run i)) q139 (Rep.reidx q130 q134) :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q24 _ r _ q135 q140 q136 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q120 (q122.run (q128.run
        (q134.run i))))) (@Transfer.Prog.models_empty q134.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q138) :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _
        (@Transfer.Prog.models_push _ _ _ q24 _ r _ q135 q139 q136) :); have q144 := (@Transfer.Prog.models_push q134.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty (abc z)) q44 (fun i => ⟨PUnit.unit, letters (q120 (q122.run (q128.run (q134.run i))))⟩) (fun i => { a := q123 (q128.run (q134.run i)), r := q135 i }) q142 q143 :);
        have q145 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q144 :); have q146 := (@Transfer.Prog.fits q134.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr (letters ρ.1.1.1.2) { a := ρ.1.1.2, r := ρ.2 }) (fun ρ => Kiln.cord ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q24 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
        (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) r) (exprs q44) (fun i => ⟨⟨⟨⟨PUnit.unit, q120 (q122.run (q128.run (q134.run i)))⟩, q123 (q128.run (q134.run i))⟩, q129
        (q134.run i)⟩, q135 i⟩) q141 q145 :); (Transfer.doneBase q134.stage _ q146 :) :); (Transfer.discharge _ _ q24 _ _ q133 q147 :) :); (Transfer.discharge _ _ (batches a) _ _ q127 q148 :) :); (Transfer.discharge _ _ q11 _ _
        (@Transfer.Prog.rep_readType q119 _ _ _ _ (@Transfer.Prog.models_push q119 (PUnit.{1}) _ q4 _ z.f _ q120 (@Transfer.Prog.models_empty q119) q121)) q149 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q119 (Type 2) Frame) q151 :)
      have q213 := fun (q162 : ShelfModel.Stage) => have q211 := (fun (q163 : ShelfModel.Sample → Frame) (q164 : Rep q162 z.f q163) => have q209 := (fun (q165 : Reidx q162) (q166 : (i : ShelfModel.Sample) → Shape (q163 (q165.run i)).g)
        (q167 : Rep q165.stage a.val q166) => have q168 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q163 (q165.run i)) (@Transfer.Prog.models_empty q165.stage) (Rep.reidx q164 q165) :);
        have q169 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q166 q168 q167 :); have q170 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q169 :); have q208 := (fun
        (q171 : Reidx q165.stage) (q172 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q163 (q165.run (q171.run i))).C) (q166 (q171.run i))) (q173 : Rep q171.stage x q172) => have q206 := (fun (q174 : Reidx q171.stage)
        (q175 : (i : ShelfModel.Sample) → (q163 (q165.run (q171.run (q174.run i)))).K.V) (q176 : Rep q174.stage i q175) => have q177 := (Rep.reidx (Rep.reidx (Rep.reidx q164 q165) q171) q174 :); have q178 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q4 _ z.f _ (fun i => q163 (q165.run (q171.run (q174.run i)))) (@Transfer.Prog.models_empty q174.stage) q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q166 (q171.run
        (q174.run i))) q178 (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q166 q167 q171) q174) :); have q180 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q179 :); have q205 := (fun (q181 : Reidx q174.stage)
        (q182 : (i : ShelfModel.Sample) → Voice (q166 (q171.run (q174.run (q181.run i))))) (q183 : Rep q181.stage r q182) => have q184 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q163 (q165.run (q171.run (q174.run
        (q181.run i))))) (@Transfer.Prog.models_empty q181.stage) (Rep.reidx q177 q181) :); have q185 := (Rep.reidx (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q166 q167 q171) q174) q181 :);
        have q186 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q166 (q171.run (q174.run (q181.run i)))) q184 q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.2) q24 _ r _ q182 q186 q183 :); have q188 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q187 :); have q204 := (fun (q189 : Reidx q181.stage) (q190 : (i : ShelfModel.Sample) → Frame.Cmd (q163 (q165.run
        (q171.run (q174.run (q181.run (q189.run i)))))) (q182 (q189.run i))) (q191 : Rep q189.stage t q190) => have q192 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q163 (q165.run (q171.run (q174.run (q181.run
        (q189.run i)))))) (@Transfer.Prog.models_empty q189.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q177 q181) q189) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q166 (q171.run (q174.run
        (q181.run (q189.run i))))) q192 (Rep.reidx q185 q189) :); have q194 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q172 q173 q174) q181) q189 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q172 (q174.run (q181.run (q189.run i)))) q193 q194 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q175 (q181.run
        (q189.run i))) q195 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q175 q176 q181) q189) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) q24 _ r _ (fun i => q182 (q189.run i)) q196
        (@Rep.reidx _ q24 _ r q182 q183 q189) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) q34 _ t _ q190 q197 q191 :); have q199 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q192 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q175 q176 q181) q189)) :); have q200 := (@Transfer.Prog.models_push q189.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i) (fun i => ⟨PUnit.unit, q163 (q165.run (q171.run (q174.run (q181.run (q189.run i)))))⟩) (fun i => some (q175 (q181.run (q189.run i)))) q192 q199 :);
        have q201 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q166 (q171.run (q174.run (q181.run (q189.run i))))) q200 (Rep.reidx q185 q189) :); have q202 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q201 :); have q203 := (@Transfer.Prog.fits q189.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) × Frame.Cmd ρ.1.1.1.1.2 ρ.2) (fun ρ => Mold ρ.1.1.1.1.1.2 (some ρ.1.1.2) ρ.1.1.1.1.2) (fun ρ => Kiln.glass ρ.1.1.1.2 (some ρ.1.1.2) (Kiln.melted ρ.1.2 ρ.2 ρ.1.1.2 0))
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) q34 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) (fun ρ => Voice ρ.1.1.2) q24 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ρ.1.1.2.K.V) (Input.loc z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) i) r) t) (scenes (hot z i) a) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q163 (q165.run (q171.run (q174.run
        (q181.run (q189.run i)))))⟩, q166 (q171.run (q174.run (q181.run (q189.run i))))⟩, q172 (q174.run (q181.run (q189.run i)))⟩, q175 (q181.run (q189.run i))⟩, q182 (q189.run i)⟩, q190 i⟩) q198 q202 :);
        (Transfer.doneBase q189.stage _ q203 :) :); (Transfer.discharge _ _ q34 _ _ q188 q204 :) :); (Transfer.discharge _ _ q24 _ _ q180 q205 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q164 q165) q171))) q206 :) :); (Transfer.discharge _ _ (batches a) _ _ q170 q208 :) :);
        (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q162 _ _ _ _ (@Transfer.Prog.models_push q162 (PUnit.{1}) _ q4 _ z.f _ q163 (@Transfer.Prog.models_empty q162) q164)) q209 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q162 (Type 2) Frame) q211 :)
      have q231 := fun (q1 : ShelfModel.Stage) => have q229 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q227 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).K.V) (q7 : Rep q5.stage i q6) =>
        have q225 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q8.run i))).g) (q10 : Rep q8.stage a.val q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
        (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q13 :); have q224 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q8.run (q15.run i)))).C) (q9 (q15.run i)))
        (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run i)) q18 (@Rep.reidx _ q11 _ a.val q9 q10 q15) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Voice ρ.2) _ _ q19 :); have q223 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → Voice (q9 (q15.run (q21.run i)))) (q23 : Rep q21.stage r q22) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q8) q15) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Rep.reidx
        (@Rep.reidx _ q11 _ a.val q9 q10 q15) q21 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q21.run i))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.2) q24 _ r _ q22 q28 q23 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q29 :); have q222 := (fun (q31 : Reidx q21.stage) (q32 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run (q8.run
        (q15.run (q21.run (q31.run i)))))) (q22 (q31.run i))) (q33 : Rep q31.stage t q32) => have q35 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q6 q7 q8) q15) q21) q31 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ z.f _ q25 q31) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q6 (q8.run (q15.run (q21.run (q31.run i))))) q36 q35 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q37 :);
        have q39 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i) (fun i => ⟨PUnit.unit, q2 (q5.run
        (q8.run (q15.run (q21.run (q31.run i)))))⟩) (fun i => some (q6 (q8.run (q15.run (q21.run (q31.run i)))))) q36 q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q21.run
        (q31.run i)))) q39 (@Rep.reidx _ q11 _ a.val _ q27 q31) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (batches a) _ x _ (fun i => q16 (q21.run (q31.run i))) q40 (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q16 q17 q21) q31) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q24 _ r _ (fun i => q22 (q31.run i)) q41 (Rep.reidx q23 q31) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
        (abc._proof_1 z) _ q36 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))))
        (@Transfer.Prog.models_empty q31.stage) q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q43 _
        (fun i => Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))))) (@Transfer.Prog.models_empty q31.stage) q48 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _
        (@Transfer.Prog.models_push _ _ _ q24 _ r _ _ (@Transfer.Prog.models_push _ _ _ q11 _ a.val _ _ q36 (@Rep.reidx _ q11 _ a.val _ q27 q31)) (Rep.reidx q23 q31)) :); have q76 := (@Transfer.Prog.models_push q31.stage
        ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q44 (fun i => ⟨PUnit.unit, letters (q2 (q5.run (q8.run (q15.run (q21.run
        (q31.run i))))))⟩) (fun i => { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }) q47 q75 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q21.run
        (q31.run i)))) q36 (@Rep.reidx _ q11 _ a.val _ q27 q31) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q24 _ r _ (fun i => q22 (q31.run i)) q113 (Rep.reidx q23 q31) :); have q115 := (Transfer.Prog.models_push _
        (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q34 _ t _ q32 q114 q33 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q112) _ q115 :); have q117 := (@Transfer.Prog.models_push q31.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors q44) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q65 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty (abc z)) q44) (heat t) (fun i => ⟨⟨PUnit.unit, letters (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i))))))⟩, { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }⟩) (fun i =>
        q32 i) q76 q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q117 (@Transfer.tr_std q31.stage ℝ 0) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q16 (q21.run (q31.run i))) q113 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q16 q17 q21) q31) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q24 _ r _
        (fun i => q22 (q31.run i)) q154 (Rep.reidx q23 q31) :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q153) _ q155 :); have q157 := (@Transfer.Prog.models_push q31.stage
        ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q44) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors q44) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q65
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q44) (heat t)) 0) (cord x r) (fun i => ⟨⟨⟨⟨PUnit.unit, letters (q2 (q5.run (q8.run (q15.run (q21.run
        (q31.run i))))))⟩, { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }⟩, q32 i⟩, 0⟩) (fun i => Kiln.cord (q16 (q21.run (q31.run i))) (q22 (q31.run i))) q118 q156 :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _
        (@see._proof_1 (abc z) q44 (heat t) 0 (cord x r)) _ q157 :); have q159 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q43 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) Transfer.Prog.empty q43) (see (heat t) 0 (cord x r)) (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))))⟩) (fun i =>
        { target := { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }, sensor := q32 i, offset := 0, expr := Kiln.cord (q16 (q21.run (q31.run i))) (q22 (q31.run i)) }) q49 q158 :);
        have q160 := (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q159 :); have q161 := (@Transfer.Prog.models_push ((q31.stage : ShelfModel.Stage) :) ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle
        (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) (((fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) : ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle
        (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2 → Type 1)) :) (((HFinset q43) : Obj) :) (((Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2)
        (fun ρ => Voice ρ.1.2) q24 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (batches a) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Shape ρ.1.2.g) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) (hot z i)) a.val) x) r) : (Transfer.Prog.Env ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2))) :)
        (((line x t) : (Guard (abc z))) :) (((fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))⟩, some (q6 (q8.run (q15.run (q21.run (q31.run i)))))⟩, q9 (q15.run (q21.run (q31.run i)))⟩, q16 (q21.run
        (q31.run i))⟩, q22 (q31.run i)⟩) : (ShelfModel.Sample → (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2)) :) (((fun i =>
        {{ target := { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }, sensor := q32 i, offset := 0, expr := Kiln.cord (q16 (q21.run (q31.run i))) (q22 (q31.run i)) }}) : ((i : ShelfModel.Sample) → Finset (Alphabet.Claim
        (letters (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))))))) :) q42 q160 :); have q214 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q213) _ (@Transfer.Prog.models_push _ _ _ q34 _ t _ q32
        (@Transfer.Prog.models_push _ _ _ q24 _ r _ _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q154 q35) (Rep.reidx q23 q31)) q33) :); have q215 := (@Transfer.Prog.models_push q31.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) × Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) (fun ρ =>
        Mold ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2) (scenes (hot z i) a) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ =>
        Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) (HFinset q43) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q24
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ =>
        Shape ρ.1.2.g) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i)) a.val) x) r) (line x t)) (charm x t i)
        (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))⟩, some (q6 (q8.run (q15.run (q21.run (q31.run i)))))⟩, q9 (q15.run (q21.run (q31.run i)))⟩, q16 (q21.run (q31.run i))⟩, q22
        (q31.run i)⟩, {{ target := { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }, sensor := q32 i, offset := 0, expr := Kiln.cord (q16 (q21.run (q31.run i))) (q22 (q31.run i)) }}⟩) (fun i => Kiln.glass (q16 (q21.run
        (q31.run i))) (some (q6 (q8.run (q15.run (q21.run (q31.run i)))))) (Kiln.melted (q22 (q31.run i)) (q32 i) (q6 (q8.run (q15.run (q21.run (q31.run i))))) 0)) q161 q214 :); have q216 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ u, Ties
        (Kiln.hear ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.2) u ∧ ρ.2 = Kiln.glass ρ.1.1.1.2 ρ.1.1.1.1.1.2 u) _ _ q215 :);
        have q220 : (∀ (q217 : ShelfModel.Sample), ∃ u, Ties (Kiln.hear (q16 (q21.run (q31.run q217))) (q22 (q31.run q217)) (some (q6 (q8.run (q15.run (q21.run
          (q31.run q217)))))) {{ target := { a := q9 (q15.run (q21.run (q31.run q217))), r := q22 (q31.run q217) }, sensor := q32 q217, offset := 0, expr := Kiln.cord (q16 (q21.run (q31.run q217))) (q22 (q31.run q217)) }}) u ∧ Kiln.glass
          (q16 (q21.run (q31.run q217))) (some (q6 (q8.run (q15.run (q21.run (q31.run q217)))))) (Kiln.melted (q22 (q31.run q217)) (q32 q217) (q6 (q8.run (q15.run (q21.run (q31.run q217))))) 0) = Kiln.glass (q16 (q21.run (q31.run q217)))
          (some (q6 (q8.run (q15.run (q21.run (q31.run q217)))))) u) := (fun (q217 : ShelfModel.Sample) => let q218 := (q15.run (q21.run (q31.run q217)) :); (@q0 (q2 (q5.run (q8.run q218))) (q6 (q8.run q218)) (q9 q218) (q16 (q21.run
        (q31.run q217))) (q22 (q31.run q217)) (q32 q217) :) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q216 q220) :) :); (Transfer.discharge _ _ q34 _ _ q30 q222 :) :); (Transfer.discharge _ _ q24 _ _ q20 q223 :) :);
        (Transfer.discharge _ _ (batches a) _ _ q14 q224 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q225 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3)) q227 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q229 :)
      exact Transfer.doneClose _ _ q231); clear x r t i depicts_smelt h ht; intro capture i capture x r t)
  refine ⟨_,?_,rfl⟩
  change Ties (Kiln.hear x r (some i) (Kiln.line x r t 0)) _
  rw [Kiln.hear_line]

/-- Output eye test knows claim because taps full label. Hence membership in
subzone can use any solution with desired output, enabling intersection and roll-preimage rules. -/
private theorem lock (h : x.Sings r) (ht : z.Valid t) {o} :
    (Slice ω (hot z i)).motor.Knows o ((x.rawPlan r h).lockup) (x.line t) := by
  have e : (x.rawPlan r h).lockup = {see (seeAll a) 0 (x.rod r)} := bot_sup_eq _
  refine sparks_knows h (Plan.ok_lockup _) (by rw [e,root_see]; exact x.footprint r)
    (x.line_ok h ht) (x.line_foot _) ?_
  rw [e]
  (suffices q0 : ∀ (F : Frame) (capture : Shape F.g) {r : Voice capture} {t : Frame.Cmd F r}, Frame.Valid F t → ∀ (i : F.K.V) (x : Bundle (Catalog.tokens F.C) capture), Test.pull (Assign.panel (spark (some i) (Kiln.slot x r))
     (some i) {{ target := { a := capture, r := r }, sensor := t, offset := 0, expr := Kiln.cord x r }}) (Kiln.slot x r).tag.r.code ≤ Test.pull (Assign.panel (spark (some i) (Kiln.slot x r))
     (some i) {{ target := port F capture, sensor := eye F capture, offset := 0, expr := Kiln.rod x r }}) (Kiln.slot x r).tag.r.code from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q10 := Input.shapes z
      let q17 := Input.Voices z a
      let q53 := claims (abc z)
      let q54 := medium r
      have q55 := @HFinset.instSingletonEl._proof_1 q53 (see (heat t) 0 (cord x r))
      let q75 := targets (abc z)
      have q84 := fun (q60 : ShelfModel.Stage) => have q82 := (fun (q61 : ShelfModel.Sample → Frame) (q62 : Rep q60 z.f q61) => have q80 := (fun (q63 : Reidx q60) (q64 : (i : ShelfModel.Sample) → Shape (q61 (q63.run i)).g)
        (q65 : Rep q63.stage a.val q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q61 (q63.run i)) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q62 q63) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q64 q66 q65 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q67 :); have q79 := (fun (q69 : Reidx q63.stage)
        (q70 : (i : ShelfModel.Sample) → Voice (q64 (q69.run i))) (q71 : Rep q69.stage r q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q61 (q63.run (q69.run i)))
        (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q62 q63) q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q64 (q69.run i)) q72 (@Rep.reidx _ q10 _ a.val q64 q65 q69) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q17 _ r _ q70 q73 q71 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q61 (q63.run (q69.run i))))
        (@Transfer.Prog.models_empty q69.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q72) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q76 :); have q78 := (@Transfer.Prog.fits q69.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ => { a := ρ.1.2, r := ρ.2 }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q17
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) r) q75 (fun i => ⟨⟨⟨PUnit.unit, q61 (q63.run (q69.run i))⟩, q64
        (q69.run i)⟩, q70 i⟩) q74 q77 :); (Transfer.doneBase q69.stage _ q78 :) :); (Transfer.discharge _ _ q17 _ _ q68 q79 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q60 _ _ _ _ (@Transfer.Prog.models_push q60
        (PUnit.{1}) _ q4 _ z.f _ q61 (@Transfer.Prog.models_empty q60) q62)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type 2) Frame) q82 :)
      have q123 := fun (q87 : ShelfModel.Stage) => have q121 := (fun (q88 : ShelfModel.Sample → Frame) (q89 : Rep q87 z.f q88) => have q119 := (fun (q90 : Reidx q87) (q91 : (i : ShelfModel.Sample) → Shape (q88 (q90.run i)).g)
        (q92 : Rep q90.stage a.val q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q88 (q90.run i)) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx q89 q90) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q91 q93 q92 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q94 :); have q118 := (fun (q96 : Reidx q90.stage)
        (q97 : (i : ShelfModel.Sample) → Voice (q91 (q96.run i))) (q98 : Rep q96.stage r q97) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q88 (q90.run (q96.run i)))
        (@Transfer.Prog.models_empty q96.stage) (Rep.reidx (Rep.reidx q89 q90) q96) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q91 (q96.run i)) q99 (@Rep.reidx _ q10 _ a.val q91 q92 q96) :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q17 _ r _ q97 q100 q98 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q101 :); have q116 := (fun (q103 : Reidx q96.stage)
        (q104 : (i : ShelfModel.Sample) → Frame.Cmd (q88 (q90.run (q96.run (q103.run i)))) (q97 (q103.run i))) (q105 : Rep q103.stage t q104) => have q106 := (Rep.reidx (Rep.reidx (Rep.reidx q89 q90) q96) q103 :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q88 (q90.run (q96.run (q103.run i)))) (@Transfer.Prog.models_empty q103.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q10 _ a.val _ (fun i => q91 (q96.run (q103.run i))) q107 (@Rep.reidx _ q10 _ a.val _ (@Rep.reidx _ q10 _ a.val q91 q92 q96) q103) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q17 _ r _ (fun i =>
        q97 (q103.run i)) q108 (Rep.reidx q98 q103) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd z r) _ t _ q104 q109 q105 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Alphabet)
        (fixed Alphabet) _ (abc z) _ (fun i => letters (q88 (q90.run (q96.run (q103.run i))))) (@Transfer.Prog.models_empty q103.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q107) :);
        have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ q109 :); have q113 := (@Transfer.Prog.models_push q103.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q54 (fun i => ⟨PUnit.unit, letters (q88 (q90.run (q96.run (q103.run i))))⟩) (fun i =>
        { a := q91 (q96.run (q103.run i)), r := q97 (q103.run i) }) q111 q112 :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q113 :); have q115 := (@Transfer.Prog.fits q103.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ => ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2)
        (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd z r) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) r) t) (sensors q54) (fun i => ⟨⟨⟨⟨PUnit.unit, q88 (q90.run (q96.run (q103.run i)))⟩, q91 (q96.run (q103.run i))⟩, q97
        (q103.run i)⟩, q104 i⟩) q110 q114 :); (Transfer.doneBase q103.stage _ q115 :) :); (Transfer.discharge _ _ (Input.Cmd z r) _ _ q102 q116 :) :); (Transfer.discharge _ _ q17 _ _ q95 q118 :) :); (Transfer.discharge _ _ q10 _ _
        (@Transfer.Prog.rep_readType q87 _ _ _ _ (@Transfer.Prog.models_push q87 (PUnit.{1}) _ q4 _ z.f _ q88 (@Transfer.Prog.models_empty q87) q89)) q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 2) Frame) q121 :)
      have q164 := fun (q130 : ShelfModel.Stage) => have q162 := (fun (q131 : ShelfModel.Sample → Frame) (q132 : Rep q130 z.f q131) => have q160 := (fun (q133 : Reidx q130) (q134 : (i : ShelfModel.Sample) → Shape (q131 (q133.run i)).g)
        (q135 : Rep q133.stage a.val q134) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q131 (q133.run i)) (@Transfer.Prog.models_empty q133.stage) (Rep.reidx q132 q133) :);
        have q137 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q134 q136 q135 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q137 :); have q159 := (fun
        (q139 : Reidx q133.stage) (q140 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q131 (q133.run (q139.run i))).C) (q134 (q139.run i))) (q141 : Rep q139.stage x q140) => have q142 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q131 (q133.run (q139.run i))) (@Transfer.Prog.models_empty q139.stage) (Rep.reidx (Rep.reidx q132 q133) q139) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i =>
        q134 (q139.run i)) q142 (@Rep.reidx _ q10 _ a.val q134 q135 q139) :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q143 :); have q158 := (fun (q145 : Reidx q139.stage) (q146 : (i : ShelfModel.Sample) → Voice
        (q134 (q139.run (q145.run i)))) (q147 : Rep q145.stage r q146) => have q148 := (Rep.reidx (Rep.reidx (Rep.reidx q132 q133) q139) q145 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q131 (q133.run
        (q139.run (q145.run i)))) (@Transfer.Prog.models_empty q145.stage) q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q134 (q139.run (q145.run i))) q149 (@Rep.reidx _ q10 _ a.val _
        (@Rep.reidx _ q10 _ a.val q134 q135 q139) q145) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q140 (q145.run i)) q150 (Rep.reidx q141 q145) :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q17 _ r _ q146 q151 q147 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q131 (q133.run (q139.run
        (q145.run i))))) (@Transfer.Prog.models_empty q145.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q149) :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _
        (@Transfer.Prog.models_push _ _ _ q17 _ r _ q146 q150 q147) :); have q155 := (@Transfer.Prog.models_push q145.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty (abc z)) q54 (fun i => ⟨PUnit.unit, letters (q131 (q133.run (q139.run (q145.run i))))⟩) (fun i => { a := q134 (q139.run (q145.run i)), r := q146 i }) q153 q154 :);
        have q156 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q155 :); have q157 := (@Transfer.Prog.fits q145.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr (letters ρ.1.1.1.2) { a := ρ.1.1.2, r := ρ.2 }) (fun ρ => Kiln.cord ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
        (fun ρ => Shape ρ.2.g) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) r) (exprs q54) (fun i => ⟨⟨⟨⟨PUnit.unit, q131 (q133.run (q139.run (q145.run i)))⟩, q134 (q139.run (q145.run i))⟩, q140
        (q145.run i)⟩, q146 i⟩) q152 q156 :); (Transfer.doneBase q145.stage _ q157 :) :); (Transfer.discharge _ _ q17 _ _ q144 q158 :) :); (Transfer.discharge _ _ (batches a) _ _ q138 q159 :) :); (Transfer.discharge _ _ q10 _ _
        (@Transfer.Prog.rep_readType q130 _ _ _ _ (@Transfer.Prog.models_push q130 (PUnit.{1}) _ q4 _ z.f _ q131 (@Transfer.Prog.models_empty q130) q132)) q160 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q130 (Type 2) Frame) q162 :)
      let q171 := see (seeAll a) 0 (rod x r)
      have q172 := @see._proof_1 (abc z) (socket a) (seeAll a) 0 (rod x r)
      let q182 : (Guard (abc z)) := {q171}
      have q202 := fun (q1 : ShelfModel.Stage) => have q200 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q198 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q196 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Voice ρ.2) _ _ q12 :); have q195 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Voice (q8 (q14.run i))) (q16 : Rep q14.stage r q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i =>
        q2 (q5.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8
        (q14.run i)) q18 (@Rep.reidx _ q10 _ a.val q8 q9 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q17 _ r _ q15 q19 q16 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q20 :);
        have q193 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run (q7.run (q14.run (q22.run i))))) (q15 (q22.run i))) (q24 : Rep q22.stage t q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q7) q14) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q14.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx
        (@Rep.reidx _ q10 _ a.val q8 q9 q14) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q22.run i))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.2) q17 _ r _ (fun i => q15 (q22.run i)) q28 (Rep.reidx q16 q22) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd z r) _ t _ q23 q29 q24 :); have q31 := (Transfer.Prog.tr_readProp _
        (fun ρ => Frame.Valid ρ.1.1.1.2 ρ.2) _ _ q30 :); have q192 := (fun (q32 : Reidx q22.stage) (q33 : ∀ (i : ShelfModel.Sample), Frame.Valid (q2 (q5.run (q7.run (q14.run (q22.run (q32.run i)))))) (q23 (q32.run i))) => have q190 := (fun
        (q34 : Reidx q32.stage) (q35 : (i : ShelfModel.Sample) → (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run i))))))).K.V) (q36 : Rep q34.stage i q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
        (fun i => q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run i))))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q25 q32) q34) :); have q38 := (Rep.reidx
        (@Rep.reidx _ q10 _ a.val _ q27 q32) q34 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q22.run (q32.run (q34.run i))))) q37 q38 :); have q40 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q39 :); have q189 := (fun (q41 : Reidx q34.stage) (q42 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run
        (q41.run i)))))))).C) (q8 (q14.run (q22.run (q32.run (q34.run (q41.run i))))))) (q43 : Rep q41.stage x q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q14.run (q22.run
        (q32.run (q34.run (q41.run i)))))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q25 q32) q34) q41) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
        (hot._proof_1 z i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q44 (@Rep.reidx _ _ _ i q35 q36 q41)) :); have q46 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i) (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))⟩) (fun i => some (q35 (q41.run i))) q44 q45 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q10 _ a.val _ (fun i => q8 (q14.run (q22.run (q32.run (q34.run (q41.run i)))))) q44 (@Rep.reidx _ q10 _ a.val _ q38 q41) :); have q48 := (Transfer.Prog.models_push _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ q42 q47 q43 :); have q49 := (Rep.reidx (@Rep.reidx _ q17 _ r _ (@Rep.reidx _ q17 _ r _ (Rep.reidx q16 q22) q32) q34) q41 :); have q50 := (Transfer.Prog.models_push _
        (fun ρ => Voice ρ.1.2) q17 _ r _ (fun i => q15 (q22.run (q32.run (q34.run (q41.run i))))) q48 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@slot._proof_1 z a x r) _ q50 :); have q52 := (@Transfer.Prog.models_push q41.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) (hot z i)) (slot x r) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))⟩, some (q35 (q41.run i))⟩) (fun i => Kiln.slot (q42 i) (q15 (q22.run (q32.run
        (q34.run (q41.run i)))))) q46 q51 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q44 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q5.run
        (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i))))))))) (@Transfer.Prog.models_empty q41.stage) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q53 _ (fun i => Alphabet.Claim (letters (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i))))))))))
        (@Transfer.Prog.models_empty q41.stage) q58 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ (@Transfer.Prog.models_push _ _ _ q17 _ r _ _ q47 q49) :);
        have q86 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q54 (fun i =>
        ⟨PUnit.unit, letters (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i))))))))⟩) (fun i => { a := q8 (q14.run (q22.run (q32.run (q34.run (q41.run i))))), r := q15 (q22.run (q32.run (q34.run
        (q41.run i)))) }) q57 q85 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q17 _ r _ (fun i => q15 (q22.run (q32.run (q34.run (q41.run i))))) q47 q49 :); have q125 := (Rep.reidx (@Rep.reidx _ _ _ t _
        (@Rep.reidx _ _ _ t q23 q24 q32) q34) q41 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd z r) _ t _ (fun i => q23 (q32.run (q34.run (q41.run i)))) q124 q125 :);
        have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q123) _ q126 :); have q128 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors q54)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q54) (heat t) (fun i => ⟨⟨PUnit.unit, letters (q2 (q5.run
        (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i))))))))⟩, { a := q8 (q14.run (q22.run (q32.run (q34.run (q41.run i))))), r := q15 (q22.run (q32.run (q34.run (q41.run i)))) }⟩) (fun i => q23 (q32.run (q34.run
        (q41.run i)))) q86 q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q128 (@Transfer.tr_std q41.stage ℝ 0) :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q164) _ q50 :); have q166 := (@Transfer.Prog.models_push q41.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q54)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors q54)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q54) (heat t)) 0) (cord x r) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, letters (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i))))))))⟩, { a := q8 (q14.run (q22.run (q32.run (q34.run (q41.run i))))), r := q15 (q22.run (q32.run (q34.run (q41.run i)))) }⟩, q23 (q32.run
        (q34.run (q41.run i)))⟩, 0⟩) (fun i => Kiln.cord (q42 i) (q15 (q22.run (q32.run (q34.run (q41.run i)))))) q129 q165 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) q54 (heat t) 0 (cord x r)) _ q166 :);
        have q168 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q53 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q53) (see (heat t) 0 (cord x r))
        (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))))⟩) (fun i =>
        { target := { a := q8 (q14.run (q22.run (q32.run (q34.run (q41.run i))))), r := q15 (q22.run (q32.run (q34.run (q41.run i)))) }, sensor := q23 (q32.run (q34.run (q41.run i))), offset := 0, expr := Kiln.cord (q42 i) (q15 (q22.run
        (q32.run (q34.run (q41.run i))))) }) q59 q167 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q168 :); have q170 := (@Transfer.Prog.models_push ((q41.stage : ShelfModel.Stage) :)
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2)) (((fun ρ => Finset (Alphabet.Claim (letters ρ.1.1.2))) : ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key
        (letters ρ.1.2) → Type 1)) :) (((HFinset q53) : Obj) :) (((Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Alphabet.Key (letters ρ.1.2)) (keys (abc z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
        (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i)) (slot x r)) : (Transfer.Prog.Env ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key
        (letters ρ.1.2)))) :) (((line x t) : (Guard (abc z))) :) (((fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))⟩, some (q35 (q41.run i))⟩, Kiln.slot (q42 i) (q15 (q22.run (q32.run
        (q34.run (q41.run i)))))⟩) : (ShelfModel.Sample → (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Alphabet.Key (letters ρ.1.2))) :) (((fun i =>
        {{ target := { a := q8 (q14.run (q22.run (q32.run (q34.run (q41.run i))))), r := q15 (q22.run (q32.run (q34.run (q41.run i)))) }, sensor := q23 (q32.run (q34.run (q41.run i))), offset := 0, expr := Kiln.cord (q42 i) (q15 (q22.run
        (q32.run (q34.run (q41.run i))))) }}) : ((i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))))))) :) q52 q169 :);
        have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (@socket._proof_1 z a) _ q47 :); have q174 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a) (fun i => ⟨PUnit.unit, letters (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i))))))))⟩) (fun i => port (q2 (q5.run (q7.run (q14.run (q22.run
        (q32.run (q34.run (q41.run i)))))))) (q8 (q14.run (q22.run (q32.run (q34.run (q41.run i))))))) q57 q173 :); have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (@seeAll._proof_1 z a) _ q47 :);
        have q176 := (@Transfer.Prog.models_push q41.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors (socket a)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a)) (seeAll a) (fun i => ⟨⟨PUnit.unit, letters (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i))))))))⟩, port
        (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))) (q8 (q14.run (q22.run (q32.run (q34.run (q41.run i))))))⟩) (fun i => eye (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))) (q8
        (q14.run (q22.run (q32.run (q34.run (q41.run i))))))) q174 q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q176 (@Transfer.tr_std q41.stage ℝ 0) :);
        have q178 := (Transfer.Prog.rep_read _ _ _ _ _ (@rod._proof_1 z a x r) _ q50 :); have q179 := (@Transfer.Prog.models_push q41.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ =>
        Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs (socket a)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors (socket a)) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty (abc z)) (socket a)) (seeAll a)) 0) (rod x r) (fun i => ⟨⟨⟨⟨PUnit.unit, letters (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i))))))))⟩, port (q2 (q5.run (q7.run (q14.run
        (q22.run (q32.run (q34.run (q41.run i)))))))) (q8 (q14.run (q22.run (q32.run (q34.run (q41.run i))))))⟩, eye (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))) (q8 (q14.run (q22.run (q32.run (q34.run
        (q41.run i))))))⟩, 0⟩) (fun i => Kiln.rod (q42 i) (q15 (q22.run (q32.run (q34.run (q41.run i)))))) q177 q178 :); have q180 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q53
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q53) q171 (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))))⟩)
        (fun i => { target := port (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))) (q8 (q14.run (q22.run (q32.run (q34.run (q41.run i)))))), sensor := eye (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run
                      (q41.run i)))))))) (q8 (q14.run (q22.run (q32.run (q34.run (q41.run i)))))), offset := 0, expr := Kiln.rod (q42 i) (q15 (q22.run (q32.run (q34.run (q41.run i))))) }) q59
        (Transfer.Prog.rep_read _ _ _ _ _ q172 _ q179) :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q53 q171) _ q180 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
        (letters ρ.1.1.1.2))) (HFinset q53) _ q182 _ (fun i => {{ target := port (q2 (q5.run (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))) (q8 (q14.run (q22.run (q32.run (q34.run (q41.run i)))))), sensor := eye (q2 (q5.run
                                                                    (q7.run (q14.run (q22.run (q32.run (q34.run (q41.run i)))))))) (q8 (q14.run (q22.run (q32.run (q34.run (q41.run i)))))), offset := 0, expr := Kiln.rod (q42 i) (q15 (q22.run
        (q32.run (q34.run (q41.run i))))) }}) q170 q181 :); have q184 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.pull (Assign.panel (spark ρ.1.1.1.2 ρ.1.1.2) ρ.1.1.1.2 ρ.1.2) ρ.1.1.2.tag.r.code ≤ Test.pull (Assign.panel
        (spark ρ.1.1.1.2 ρ.1.1.2) ρ.1.1.1.2 ρ.2) ρ.1.1.2.tag.r.code) _ _ q183 :); have q187 := (fun (q185 : ShelfModel.Sample) => q0 _ _ (q33 (q34.run (q41.run q185))) (q35 (q41.run q185)) (q42 q185) :); have q188 := (Transfer.finish
        (sparks (hot z i) (slot x r) q182 (line x t)) _ q184 q187 :); (Transfer.doneBase q41.stage _ q188 :) :); (Transfer.discharge _ _ (batches a) _ _ q40 q189 :) :); (Transfer.discharge _ _ (Input.loc z) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q25 q32))) q190 :) :); (Transfer.dischargeProof _ _ _ ht _ q31 q192 :) :);
        (Transfer.discharge _ _ (Input.Cmd z r) _ _ q21 q193 :) :); (Transfer.discharge _ _ q17 _ _ q13 q195 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q196 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q198 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q200 :)
      exact Transfer.doneClose _ _ q202); clear x r t i lock h ht e; intro F capture r t ht i x)
  change Kiln.hear x r (some i) (Kiln.line x r t 0) ≤ Kiln.hear x r (some i) _
  rw [Kiln.hear_eye,Kiln.hear_line]
  unfold Kiln.melted
  refine ((ht i).2.1.shift _).pull_le ?_
  simp [hurdle]
  exact fun _ _ h => congrArg r.code (h.eq (f:=_root_.id) le_rfl)

/-- Local mute. -/
abbrev molten (h : x.Sings r) (t : z.Cmd r) (ht : z.Valid t) :=
  (Slice ω (hot z i)).zone (x.smelt h t ht)

theorem molten_le (h : x.Sings r) (ht : z.Valid t) :
    x.molten ω i h t ht ≤ (Slice ω (hot z i)).zone (x.rawPlan r h) :=
  (Slice ω (hot z i)).motor.plus_le (x.rawPlan r h) (x.line_ok h ht)

theorem molten_add (h : x.Sings r) {u : z.Cmd r} (ht : z.Valid t) (hu : z.Valid u) :
    x.molten ω i h (t+u) (ht.add hu) = x.molten ω i h t ht ⊓ x.molten ω i h u hu := by
  refine Eq.trans ?_ (plus_inf (Slice ω (hot z i)) (x.rawPlan r h)
    (x.line_ok h ht) (x.line_ok h hu) (fun _ => x.lock ω i h ht))
  apply (x.depicts_smelt ω i h (ht.add hu)).shows.eq
  apply Depicts.shows
  refine depicts_single ω h _ (x.line t ⊔ x.line u) (bot_sup_eq _) rfl
    (by rw [root_sup]; exact sup_le (x.line_foot t) (x.line_foot u)) ?_
  (suffices q0 : ∀ (capture : Frame) (i : capture.K.V) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) {r : Voice capture_1} {t u : Frame.Cmd capture r}, ∃ u_1, Ties (Kiln.hear x r (some i)
     ({{ target := { a := capture_1, r := r }, sensor := t, offset := 0, expr := Kiln.cord x r }} ∪ {{ target := { a := capture_1, r := r }, sensor := u, offset := 0, expr := Kiln.cord x r }})) u_1 ∧ Kiln.glass x (some i) (Kiln.melted r
     (t + u) i 0) = Kiln.glass x (some i) u_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q11 := Input.shapes z
      let q18 := batches a
      let q25 := Input.Voices z a
      let q35 := Input.Cmd z r
      let q51 := claims (abc z)
      have q52 := @HFinset.instUnionEl._proof_1 q51 (line x t) (line x u)
      let q57 := medium r
      let q58 := cord x r
      have q59 := @HFinset.instSingletonEl._proof_1 q51 (see (heat t) 0 q58)
      let q75 := targets (abc z)
      have q84 := fun (q60 : ShelfModel.Stage) => have q82 := (fun (q61 : ShelfModel.Sample → Frame) (q62 : Rep q60 z.f q61) => have q80 := (fun (q63 : Reidx q60) (q64 : (i : ShelfModel.Sample) → Shape (q61 (q63.run i)).g)
        (q65 : Rep q63.stage a.val q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q61 (q63.run i)) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q62 q63) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q64 q66 q65 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q67 :); have q79 := (fun (q69 : Reidx q63.stage)
        (q70 : (i : ShelfModel.Sample) → Voice (q64 (q69.run i))) (q71 : Rep q69.stage r q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q61 (q63.run (q69.run i)))
        (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q62 q63) q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q64 (q69.run i)) q72 (@Rep.reidx _ q11 _ a.val q64 q65 q69) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q25 _ r _ q70 q73 q71 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q61 (q63.run (q69.run i))))
        (@Transfer.Prog.models_empty q69.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q72) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q76 :); have q78 := (@Transfer.Prog.fits q69.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ => { a := ρ.1.2, r := ρ.2 }) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q25
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) r) q75 (fun i => ⟨⟨⟨PUnit.unit, q61 (q63.run (q69.run i))⟩, q64
        (q69.run i)⟩, q70 i⟩) q74 q77 :); (Transfer.doneBase q69.stage _ q78 :) :); (Transfer.discharge _ _ q25 _ _ q68 q79 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q60 _ _ _ _ (@Transfer.Prog.models_push q60
        (PUnit.{1}) _ q4 _ z.f _ q61 (@Transfer.Prog.models_empty q60) q62)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type 2) Frame) q82 :)
      let q115 := sensors q57
      have q123 := fun (q87 : ShelfModel.Stage) => have q121 := (fun (q88 : ShelfModel.Sample → Frame) (q89 : Rep q87 z.f q88) => have q119 := (fun (q90 : Reidx q87) (q91 : (i : ShelfModel.Sample) → Shape (q88 (q90.run i)).g)
        (q92 : Rep q90.stage a.val q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q88 (q90.run i)) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx q89 q90) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q91 q93 q92 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q94 :); have q118 := (fun (q96 : Reidx q90.stage)
        (q97 : (i : ShelfModel.Sample) → Voice (q91 (q96.run i))) (q98 : Rep q96.stage r q97) => have q99 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q88 (q90.run (q96.run i)))
        (@Transfer.Prog.models_empty q96.stage) (Rep.reidx (Rep.reidx q89 q90) q96) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q91 (q96.run i)) q99 (@Rep.reidx _ q11 _ a.val q91 q92 q96) :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q25 _ r _ q97 q100 q98 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q101 :); have q117 := (fun (q103 : Reidx q96.stage)
        (q104 : (i : ShelfModel.Sample) → Frame.Cmd (q88 (q90.run (q96.run (q103.run i)))) (q97 (q103.run i))) (q105 : Rep q103.stage t q104) => have q106 := (Rep.reidx (Rep.reidx (Rep.reidx q89 q90) q96) q103 :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q88 (q90.run (q96.run (q103.run i)))) (@Transfer.Prog.models_empty q103.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q11 _ a.val _ (fun i => q91 (q96.run (q103.run i))) q107 (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q91 q92 q96) q103) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q25 _ r _ (fun i =>
        q97 (q103.run i)) q108 (Rep.reidx q98 q103) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q35 _ t _ q104 q109 q105 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _
        (abc z) _ (fun i => letters (q88 (q90.run (q96.run (q103.run i))))) (@Transfer.Prog.models_empty q103.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q107) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q84) _ q109 :); have q113 := (@Transfer.Prog.models_push q103.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty (abc z)) q57 (fun i => ⟨PUnit.unit, letters (q88 (q90.run (q96.run (q103.run i))))⟩) (fun i => { a := q91 (q96.run (q103.run i)), r := q97 (q103.run i) }) q111 q112 :);
        have q114 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q113 :); have q116 := (@Transfer.Prog.fits q103.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ =>
        Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ => ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q35 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
        (fun ρ => Voice ρ.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) r) t) q115 (fun i => ⟨⟨⟨⟨PUnit.unit, q88 (q90.run
        (q96.run (q103.run i)))⟩, q91 (q96.run (q103.run i))⟩, q97 (q103.run i)⟩, q104 i⟩) q110 q114 :); (Transfer.doneBase q103.stage _ q116 :) :); (Transfer.discharge _ _ q35 _ _ q102 q117 :) :);
        (Transfer.discharge _ _ q25 _ _ q95 q118 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q87 _ _ _ _ (@Transfer.Prog.models_push q87 (PUnit.{1}) _ q4 _ z.f _ q88
        (@Transfer.Prog.models_empty q87) q89)) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q87 (Type 2) Frame) q121 :)
      have q164 := fun (q130 : ShelfModel.Stage) => have q162 := (fun (q131 : ShelfModel.Sample → Frame) (q132 : Rep q130 z.f q131) => have q160 := (fun (q133 : Reidx q130) (q134 : (i : ShelfModel.Sample) → Shape (q131 (q133.run i)).g)
        (q135 : Rep q133.stage a.val q134) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q131 (q133.run i)) (@Transfer.Prog.models_empty q133.stage) (Rep.reidx q132 q133) :);
        have q137 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q134 q136 q135 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q137 :); have q159 := (fun
        (q139 : Reidx q133.stage) (q140 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q131 (q133.run (q139.run i))).C) (q134 (q139.run i))) (q141 : Rep q139.stage x q140) => have q142 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q131 (q133.run (q139.run i))) (@Transfer.Prog.models_empty q139.stage) (Rep.reidx (Rep.reidx q132 q133) q139) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i =>
        q134 (q139.run i)) q142 (@Rep.reidx _ q11 _ a.val q134 q135 q139) :); have q144 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q143 :); have q158 := (fun (q145 : Reidx q139.stage) (q146 : (i : ShelfModel.Sample) → Voice
        (q134 (q139.run (q145.run i)))) (q147 : Rep q145.stage r q146) => have q148 := (Rep.reidx (Rep.reidx (Rep.reidx q132 q133) q139) q145 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q131 (q133.run
        (q139.run (q145.run i)))) (@Transfer.Prog.models_empty q145.stage) q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q134 (q139.run (q145.run i))) q149 (@Rep.reidx _ q11 _ a.val _
        (@Rep.reidx _ q11 _ a.val q134 q135 q139) q145) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ x _ (fun i => q140 (q145.run i)) q150 (Rep.reidx q141 q145) :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q25 _ r _ q146 q151 q147 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q131 (q133.run (q139.run
        (q145.run i))))) (@Transfer.Prog.models_empty q145.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q149) :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _
        (@Transfer.Prog.models_push _ _ _ q25 _ r _ q146 q150 q147) :); have q155 := (@Transfer.Prog.models_push q145.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty (abc z)) q57 (fun i => ⟨PUnit.unit, letters (q131 (q133.run (q139.run (q145.run i))))⟩) (fun i => { a := q134 (q139.run (q145.run i)), r := q146 i }) q153 q154 :);
        have q156 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q155 :); have q157 := (@Transfer.Prog.fits q145.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr (letters ρ.1.1.1.2) { a := ρ.1.1.2, r := ρ.2 }) (fun ρ => Kiln.cord ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q25 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) r) (exprs q57) (fun i => ⟨⟨⟨⟨PUnit.unit, q131 (q133.run (q139.run (q145.run i)))⟩, q134 (q139.run (q145.run i))⟩, q140
        (q145.run i)⟩, q146 i⟩) q152 q156 :); (Transfer.doneBase q145.stage _ q157 :) :); (Transfer.discharge _ _ q25 _ _ q144 q158 :) :); (Transfer.discharge _ _ q18 _ _ q138 q159 :) :); (Transfer.discharge _ _ q11 _ _
        (@Transfer.Prog.rep_readType q130 _ _ _ _ (@Transfer.Prog.models_push q130 (PUnit.{1}) _ q4 _ z.f _ q131 (@Transfer.Prog.models_empty q130) q132)) q160 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q130 (Type 2) Frame) q162 :)
      let q171 := HFinset q51
      have q174 := @HFinset.instSingletonEl._proof_1 q51 (see (heat u) 0 q58)
      have q210 := fun (q175 : ShelfModel.Stage) => have q208 := (fun (q176 : ShelfModel.Sample → Frame) (q177 : Rep q175 z.f q176) => have q206 := (fun (q178 : Reidx q175) (q179 : (i : ShelfModel.Sample) → Shape (q176 (q178.run i)).g)
        (q180 : Rep q178.stage a.val q179) => have q181 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q176 (q178.run i)) (@Transfer.Prog.models_empty q178.stage) (Rep.reidx q177 q178) :);
        have q182 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q179 q181 q180 :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q182 :); have q205 := (fun (q184 : Reidx q178.stage)
        (q185 : (i : ShelfModel.Sample) → Voice (q179 (q184.run i))) (q186 : Rep q184.stage r q185) => have q187 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q176 (q178.run (q184.run i)))
        (@Transfer.Prog.models_empty q184.stage) (Rep.reidx (Rep.reidx q177 q178) q184) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q179 (q184.run i)) q187
        (@Rep.reidx _ q11 _ a.val q179 q180 q184) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q25 _ r _ q185 q188 q186 :); have q190 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q189 :);
        have q204 := (fun (q191 : Reidx q184.stage) (q192 : (i : ShelfModel.Sample) → Frame.Cmd (q176 (q178.run (q184.run (q191.run i)))) (q185 (q191.run i))) (q193 : Rep q191.stage u q192) => have q194 := (Rep.reidx (Rep.reidx
        (Rep.reidx q177 q178) q184) q191 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q176 (q178.run (q184.run (q191.run i)))) (@Transfer.Prog.models_empty q191.stage) q194 :);
        have q196 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q179 (q184.run (q191.run i))) q195 (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q179 q180 q184) q191) :);
        have q197 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q25 _ r _ (fun i => q185 (q191.run i)) q196 (Rep.reidx q186 q191) :); have q198 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame.Cmd ρ.1.1.2 ρ.2) q35 _ u _ q192 q197 q193 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q176 (q178.run (q184.run (q191.run i)))))
        (@Transfer.Prog.models_empty q191.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q195) :); have q200 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ q197 :);
        have q201 := (@Transfer.Prog.models_push q191.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q57 (fun i =>
        ⟨PUnit.unit, letters (q176 (q178.run (q184.run (q191.run i))))⟩) (fun i => { a := q179 (q184.run (q191.run i)), r := q185 (q191.run i) }) q199 q200 :); have q202 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2.Sensor ρ.2) _ _ q201 :); have q203 := (@Transfer.Prog.fits q191.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ => ρ.2)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q35 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q25 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) r) u) q115 (fun i => ⟨⟨⟨⟨PUnit.unit, q176 (q178.run (q184.run (q191.run i)))⟩, q179 (q184.run
        (q191.run i))⟩, q185 (q191.run i)⟩, q192 i⟩) q198 q202 :); (Transfer.doneBase q191.stage _ q203 :) :); (Transfer.discharge _ _ q35 _ _ q190 q204 :) :); (Transfer.discharge _ _ q25 _ _ q183 q205 :) :); (Transfer.discharge _ _ q11 _ _
        (@Transfer.Prog.rep_readType q175 _ _ _ _ (@Transfer.Prog.models_push q175 (PUnit.{1}) _ q4 _ z.f _ q176 (@Transfer.Prog.models_empty q175) q177)) q206 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175 (Type 2) Frame) q208 :)
      have q271 := fun (q220 : ShelfModel.Stage) => have q269 := (fun (q221 : ShelfModel.Sample → Frame) (q222 : Rep q220 z.f q221) => have q267 := (fun (q223 : Reidx q220) (q224 : (i : ShelfModel.Sample) → Shape (q221 (q223.run i)).g)
        (q225 : Rep q223.stage a.val q224) => have q226 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q221 (q223.run i)) (@Transfer.Prog.models_empty q223.stage) (Rep.reidx q222 q223) :);
        have q227 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q224 q226 q225 :); have q228 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q227 :); have q266 := (fun
        (q229 : Reidx q223.stage) (q230 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q221 (q223.run (q229.run i))).C) (q224 (q229.run i))) (q231 : Rep q229.stage x q230) => have q264 := (fun (q232 : Reidx q229.stage)
        (q233 : (i : ShelfModel.Sample) → (q221 (q223.run (q229.run (q232.run i)))).K.V) (q234 : Rep q232.stage i q233) => have q235 := (Rep.reidx (Rep.reidx (Rep.reidx q222 q223) q229) q232 :); have q236 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q4 _ z.f _ (fun i => q221 (q223.run (q229.run (q232.run i)))) (@Transfer.Prog.models_empty q232.stage) q235 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q224 (q229.run
        (q232.run i))) q236 (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q224 q225 q229) q232) :); have q238 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q237 :); have q263 := (fun (q239 : Reidx q232.stage)
        (q240 : (i : ShelfModel.Sample) → Voice (q224 (q229.run (q232.run (q239.run i))))) (q241 : Rep q239.stage r q240) => have q242 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q221 (q223.run (q229.run (q232.run
        (q239.run i))))) (@Transfer.Prog.models_empty q239.stage) (Rep.reidx q235 q239) :); have q243 := (Rep.reidx (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q224 q225 q229) q232) q239 :);
        have q244 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q224 (q229.run (q232.run (q239.run i)))) q242 q243 :); have q245 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.2) q25 _ r _ q240 q244 q241 :); have q246 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q245 :); have q262 := (fun (q247 : Reidx q239.stage) (q248 : (i : ShelfModel.Sample) → Frame.Cmd (q221 (q223.run
        (q229.run (q232.run (q239.run (q247.run i)))))) (q240 (q247.run i))) (q249 : Rep q247.stage (t + u) q248) => have q250 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q221 (q223.run (q229.run (q232.run
        (q239.run (q247.run i)))))) (@Transfer.Prog.models_empty q247.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q235 q239) q247) :); have q251 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q224 (q229.run
        (q232.run (q239.run (q247.run i))))) q250 (Rep.reidx q243 q247) :); have q252 := (Rep.reidx (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x q230 q231 q232) q239) q247 :); have q253 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ x _ (fun i => q230 (q232.run (q239.run (q247.run i)))) q251 q252 :); have q254 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q233 (q239.run
        (q247.run i))) q253 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q233 q234 q239) q247) :); have q255 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) q25 _ r _ (fun i => q240 (q247.run i)) q254
        (@Rep.reidx _ q25 _ r q240 q241 q247) :); have q256 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) q35 _ (t + u) _ q248 q255 q249 :); have q257 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q250 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q233 q234 q239) q247)) :); have q258 := (@Transfer.Prog.models_push q247.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i) (fun i => ⟨PUnit.unit, q221 (q223.run (q229.run (q232.run (q239.run (q247.run i)))))⟩) (fun i => some (q233 (q239.run (q247.run i)))) q250 q257 :);
        have q259 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q224 (q229.run (q232.run (q239.run (q247.run i))))) q258 (Rep.reidx q243 q247) :); have q260 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q259 :); have q261 := (@Transfer.Prog.fits q247.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) × Frame.Cmd ρ.1.1.1.1.2 ρ.2) (fun ρ => Mold ρ.1.1.1.1.1.2 (some ρ.1.1.2) ρ.1.1.1.1.2) (fun ρ => Kiln.glass ρ.1.1.1.2 (some ρ.1.1.2) (Kiln.melted ρ.1.2 ρ.2 ρ.1.1.2 0))
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) q35 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) (fun ρ => Voice ρ.1.1.2) q25 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
        (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ρ.1.1.2.K.V) (Input.loc z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
        (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) i) r) (t + u)) (scenes (hot z i) a) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q221 (q223.run (q229.run (q232.run (q239.run
        (q247.run i)))))⟩, q224 (q229.run (q232.run (q239.run (q247.run i))))⟩, q230 (q232.run (q239.run (q247.run i)))⟩, q233 (q239.run (q247.run i))⟩, q240 (q247.run i)⟩, q248 i⟩) q256 q260 :); (Transfer.doneBase q247.stage _ q261 :) :);
        (Transfer.discharge _ _ q35 _ _ q246 q262 :) :); (Transfer.discharge _ _ q25 _ _ q238 q263 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q222 q223) q229))) q264 :) :); (Transfer.discharge _ _ q18 _ _ q228 q266 :) :); (Transfer.discharge _ _ q11 _ _
        (@Transfer.Prog.rep_readType q220 _ _ _ _ (@Transfer.Prog.models_push q220 (PUnit.{1}) _ q4 _ z.f _ q221 (@Transfer.Prog.models_empty q220) q222)) q267 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q220 (Type 2) Frame) q269 :)
      have q295 := fun (q1 : ShelfModel.Stage) => have q293 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q291 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).K.V) (q7 : Rep q5.stage i q6) =>
        have q289 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q8.run i))).g) (q10 : Rep q8.stage a.val q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
        (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q13 :); have q288 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q8.run (q15.run i)))).C) (q9 (q15.run i)))
        (q17 : Rep q15.stage x q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q8) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run i)) q19 (@Rep.reidx _ q11 _ a.val q9 q10 q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Voice ρ.2) _ _ q20 :); have q287 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Voice (q9 (q15.run (q22.run i)))) (q24 : Rep q22.stage r q23) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q8) q15) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q26 :); have q28 := (Rep.reidx
        (@Rep.reidx _ q11 _ a.val q9 q10 q15) q22 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run i))) q27 q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.2) q25 _ r _ q23 q29 q24 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q30 :); have q286 := (fun (q32 : Reidx q22.stage) (q33 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run (q8.run
        (q15.run (q22.run (q32.run i)))))) (q23 (q32.run i))) (q34 : Rep q32.stage t q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q32.run i))))))
        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q4 _ z.f _ q26 q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q32.run i)))) q36 (Rep.reidx q28 q32) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q25 _ r _ (fun i => q23 (q32.run i)) q37 (Rep.reidx q24 q32) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q38 :);
        have q43 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q6 q7 q8) q15) q22) q32 :); have q285 := (fun (q40 : Reidx q32.stage) (q41 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run (q8.run (q15.run
        (q22.run (q32.run (q40.run i))))))) (q23 (q32.run (q40.run i)))) (q42 : Rep q40.stage u q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q22.run (q32.run
        (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q26 q32) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q6 (q8.run
        (q15.run (q22.run (q32.run (q40.run i)))))) q44 (Rep.reidx q43 q40) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q45 :); have q47 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i) (fun i => ⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i))))))⟩) (fun i => some (q6 (q8.run
        (q15.run (q22.run (q32.run (q40.run i))))))) q44 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q32.run (q40.run i))))) q47 (@Rep.reidx _ q11 _ a.val _
        (Rep.reidx q28 q32) q40) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) q18 _ x _ (fun i => q16 (q22.run (q32.run (q40.run i)))) q48 (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x _
        (@Rep.reidx _ q18 _ x q16 q17 q22) q32) q40) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q25 _ r _ (fun i => q23 (q32.run (q40.run i))) q49 (@Rep.reidx _ q25 _ r _ (Rep.reidx q24 q32) q40) :);
        have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q44 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run
        (q40.run i)))))))) (@Transfer.Prog.models_empty q40.stage) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
        (Type 1)) _ q51 _ (fun i => Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i))))))))) (@Transfer.Prog.models_empty q40.stage) q55 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q84) _ (@Transfer.Prog.models_push _ _ _ q25 _ r _ _ (@Transfer.Prog.models_push _ _ _ q11 _ a.val _ _ q44 (@Rep.reidx _ q11 _ a.val _ (Rep.reidx q28 q32) q40)) (@Rep.reidx _ q25 _ r _
        (Rep.reidx q24 q32) q40)) :); have q86 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty
        (abc z)) q57 (fun i => ⟨PUnit.unit, letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i)))))))⟩) (fun i => { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }) q54 q85 :);
        have q124 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q22.run (q32.run (q40.run i))))) q44 (@Rep.reidx _ q11 _ a.val _ (Rep.reidx q28 q32) q40) :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q25 _ r _ (fun i => q23 (q32.run (q40.run i))) q124 (Rep.reidx (Rep.reidx q24 q32) q40) :); have q126 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame.Cmd ρ.1.1.2 ρ.2) q35 _ t _ (fun i => q33 (q40.run i)) q125 (Rep.reidx q34 q40) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q123) _ q126 :); have q128 := (@Transfer.Prog.models_push q40.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) q115 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
        (fixed Alphabet) Transfer.Prog.empty (abc z)) q57) (heat t) (fun i => ⟨⟨PUnit.unit, letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i)))))))⟩, { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run
        (q40.run i)) }⟩) (fun i => q33 (q40.run i)) q86 q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q128 (@Transfer.tr_std q40.stage ℝ 0) :); have q165 := (Transfer.Prog.models_push _
        (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) q18 _ x _ (fun i => q16 (q22.run (q32.run (q40.run i)))) q124 (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x _ (@Rep.reidx _ q18 _ x q16 q17 q22) q32) q40) :);
        have q166 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q25 _ r _ (fun i => q23 (q32.run (q40.run i))) q165 (Rep.reidx (Rep.reidx q24 q32) q40) :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q164) _ q166 :); have q168 := (@Transfer.Prog.models_push q40.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q57)
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) q115
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q57) (heat t)) 0) q58 (fun i => ⟨⟨⟨⟨PUnit.unit, letters (q2
        (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i)))))))⟩, { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }⟩, q33 (q40.run i)⟩, 0⟩) (fun i => Kiln.cord (q16 (q22.run (q32.run (q40.run i))))
        (q23 (q32.run (q40.run i)))) q129 q167 :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) q57 (heat t) 0 q58) _ q168 :); have q170 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Type 1) (fun ρ =>
        ρ.2) q51 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q51) (see (heat t) 0 q58) (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run
        (q40.run i))))))))⟩) (fun i => { target := { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }, sensor := q33 (q40.run i), offset := 0, expr := Kiln.cord (q16 (q22.run (q32.run (q40.run i)))) (q23
        (q32.run (q40.run i))) }) q56 q169 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q170 :); have q173 := (@Transfer.Prog.models_push ((q40.stage : ShelfModel.Stage) :) ((_ : PUnit.{1}) × Type 1) (((fun ρ =>
        Finset ρ.2) : ((_ : PUnit.{1}) × Type 1 → Type 1)) :) ((q171 : Obj) :) (((Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q51) : (Transfer.Prog.Env ((_ : PUnit.{1}) × Type 1))) :)
        (((line x t) : (Guard (abc z))) :) (((fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i))))))))⟩) : (ShelfModel.Sample → (_ : PUnit.{1}) × Type 1)) :) (((fun i =>
        {{ target := { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }, sensor := q33 (q40.run i), offset := 0, expr := Kiln.cord (q16 (q22.run (q32.run (q40.run i)))) (q23 (q32.run
        (q40.run i))) }}) : ((i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i))))))))))) :) q56 q172 :); have q211 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q210) _ (@Transfer.Prog.models_push _ _ _ q35 _ u _ q41 q125 q42) :); have q212 := (@Transfer.Prog.models_push q40.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) q115
        (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q57) (heat u) (fun i => ⟨⟨PUnit.unit, letters (q2 (q5.run
        (q8.run (q15.run (q22.run (q32.run (q40.run i)))))))⟩, { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }⟩) (fun i => q41 i) q86 q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ 0 _ (fun i => 0) q212 (@Transfer.tr_std q40.stage ℝ 0) :); have q214 := (@Transfer.Prog.models_push q40.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ =>
        Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q57) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target)
        (fun ρ => ρ.1.2.Sensor ρ.2) q115 (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q75 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q57) (heat u)) 0) q58
        (fun i => ⟨⟨⟨⟨PUnit.unit, letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i)))))))⟩, { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }⟩, q41 i⟩, 0⟩) (fun i => Kiln.cord (q16
        (q22.run (q32.run (q40.run i)))) (q23 (q32.run (q40.run i)))) q213 q167 :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (@see._proof_1 (abc z) q57 (heat u) 0 q58) _ q214 :); have q216 := (@Transfer.Prog.models_push q40.stage
        ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q51 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q51) (see (heat u) 0 q58) (fun i => ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run
        (q8.run (q15.run (q22.run (q32.run (q40.run i))))))))⟩) (fun i => { target := { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }, sensor := q41 i, offset := 0, expr := Kiln.cord (q16 (q22.run
                                                                              (q32.run (q40.run i)))) (q23 (q32.run (q40.run i))) }) q56 q215 :); have q217 := (Transfer.Prog.rep_read _ _ _ _ _ q174 _ q216 :);
        have q218 := (@Transfer.Prog.models_push ((q40.stage : ShelfModel.Stage) :) ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2) (((fun ρ => Finset ρ.1.2) : ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2 → Type 1)) :) ((q171 : Obj) :)
        (((Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Finset ρ.2) q171 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q51) (line x t)) : (Transfer.Prog.Env
        ((ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2))) :) (((line x u) : (Guard (abc z))) :) (((fun i => ⟨⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run
        (q40.run i))))))))⟩, {{ target := { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }, sensor := q33 (q40.run i), offset := 0, expr := Kiln.cord (q16 (q22.run (q32.run (q40.run i)))) (q23 (q32.run
        (q40.run i))) }}⟩) : (ShelfModel.Sample → (ρ : (_ : PUnit.{1}) × Type 1) × Finset ρ.2)) :) (((fun i =>
        {{ target := { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }, sensor := q41 i, offset := 0, expr := Kiln.cord (q16 (q22.run (q32.run (q40.run i)))) (q23 (q32.run
        (q40.run i))) }}) : ((i : ShelfModel.Sample) → Finset (Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i))))))))))) :) q173 q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Finset
        (Alphabet.Claim (letters ρ.1.1.1.1.2))) q171 _ (line x t ⊔ line x u) _ (fun i =>
        {{ target := { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }, sensor := q33 (q40.run i), offset := 0, expr := Kiln.cord (q16 (q22.run (q32.run (q40.run i)))) (q23 (q32.run
        (q40.run i))) }} ∪ {{ target := { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }, sensor := q41 i, offset := 0, expr := Kiln.cord (q16 (q22.run (q32.run (q40.run i)))) (q23 (q32.run
        (q40.run i))) }}) q50 (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q218) :); have q272 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.instAddElCmd._proof_1 z a r t u) _ (@Transfer.Prog.models_push _ _ _ q35 _ u _ q41 q126 q42) :);
        have q273 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q6 (q8.run (q15.run (q22.run (q32.run (q40.run i)))))) q165 (Rep.reidx q43 q40) :); have q274 := (Transfer.Prog.models_push _ (fun ρ =>
        Voice ρ.1.1.2) q25 _ r _ (fun i => q23 (q32.run (q40.run i))) q273 (Rep.reidx (Rep.reidx q24 q32) q40) :); have q275 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) q35 _ (t + u) _ (fun i => q33
        (q40.run i) + q41 i) q274 q272 :); have q276 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q271) _ q275 :); have q277 := (@Transfer.Prog.models_push q40.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) × Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) (fun ρ =>
        Mold ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2) (scenes (hot z i) a) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ =>
        Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) q171 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q25
        (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) q18 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ =>
        Shape ρ.1.2.g) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i)) a.val) x) r) (line x t ⊔ line x u)) (charm x
        (t + u) i) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q22.run (q32.run (q40.run i))))))⟩, some (q6 (q8.run (q15.run (q22.run (q32.run (q40.run i))))))⟩, q9 (q15.run (q22.run (q32.run (q40.run i))))⟩, q16 (q22.run
        (q32.run (q40.run i)))⟩, q23 (q32.run (q40.run i))⟩, {{ target := { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }, sensor := q33 (q40.run i), offset := 0, expr := Kiln.cord (q16 (q22.run
                                                                  (q32.run (q40.run i)))) (q23 (q32.run
        (q40.run i))) }} ∪ {{ target := { a := q9 (q15.run (q22.run (q32.run (q40.run i)))), r := q23 (q32.run (q40.run i)) }, sensor := q41 i, offset := 0, expr := Kiln.cord (q16 (q22.run (q32.run (q40.run i)))) (q23 (q32.run
        (q40.run i))) }}⟩) (fun i => Kiln.glass (q16 (q22.run (q32.run (q40.run i)))) (some (q6 (q8.run (q15.run (q22.run (q32.run (q40.run i))))))) (Kiln.melted (q23 (q32.run (q40.run i))) (q33 (q40.run i) + q41 i) (q6 (q8.run (q15.run
        (q22.run (q32.run (q40.run i)))))) 0)) q219 q276 :); have q278 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ u, Ties (Kiln.hear ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.2) u ∧ ρ.2 = Kiln.glass ρ.1.1.1.2 ρ.1.1.1.1.1.2 u) _ _ q277 :);
        have q283 : (∀ (q279 : ShelfModel.Sample), ∃ u, Ties (Kiln.hear (q16 (q22.run (q32.run (q40.run q279)))) (q23 (q32.run (q40.run q279))) (some (q6 (q8.run (q15.run (q22.run (q32.run (q40.run q279)))))))
          ({{ target := { a := q9 (q15.run (q22.run (q32.run (q40.run q279)))), r := q23 (q32.run (q40.run q279)) }, sensor := q33 (q40.run q279), offset := 0, expr := Kiln.cord (q16 (q22.run (q32.run (q40.run q279)))) (q23 (q32.run
          (q40.run q279))) }} ∪ {{ target := { a := q9 (q15.run (q22.run (q32.run (q40.run q279)))), r := q23 (q32.run (q40.run q279)) }, sensor := q41 q279, offset := 0, expr := Kiln.cord (q16 (q22.run (q32.run (q40.run q279)))) (q23
          (q32.run (q40.run q279))) }})) u ∧ Kiln.glass (q16 (q22.run (q32.run (q40.run q279)))) (some (q6 (q8.run (q15.run (q22.run (q32.run (q40.run q279))))))) (Kiln.melted (q23 (q32.run (q40.run q279))) (q33 (q40.run q279) + q41 q279)
          (q6 (q8.run (q15.run (q22.run (q32.run (q40.run q279)))))) 0) = Kiln.glass (q16 (q22.run (q32.run (q40.run q279)))) (some (q6 (q8.run (q15.run (q22.run (q32.run (q40.run q279))))))) u) := (fun (q279 : ShelfModel.Sample) =>
        let q280 := (q22.run (q32.run (q40.run q279)) :); let q281 := (q8.run (q15.run q280) :); (@q0 (q2 (q5.run q281)) (q6 q281) (q9 (q15.run q280)) (q16 q280) (q23 (q32.run (q40.run q279))) (q33 (q40.run q279)) (q41 q279) :) :);
        (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q278 q283) :) :); (Transfer.discharge _ _ q35 _ _ q39 q285 :) :); (Transfer.discharge _ _ q35 _ _ q31 q286 :) :); (Transfer.discharge _ _ q25 _ _ q21 q287 :) :);
        (Transfer.discharge _ _ q18 _ _ q14 q288 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q289 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
        (@Transfer.Prog.models_empty q1) q3)) q291 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q293 :)
      exact Transfer.doneClose _ _ q295); clear x r t i molten_add h u ht hu; intro capture i capture x r t u)
  refine ⟨_,?_,rfl⟩
  refine (Kiln.hear_union x r (some i) (Kiln.line x r t 0) (Kiln.line x r u 0)).trans ?_
  rw [Kiln.hear_line,Kiln.hear_line]
  simp [Kiln.melted]
  exact .refl _

theorem molten_pre (h : x.Sings r) (ht : z.Valid t) (d : Tick z.G) :
    x.molten ω i h _ (ht.waitCmd d.nonneg) =
      ((Slice ω (hot z i)).zone (x.rawPlan r h)).rollPre (z.G.res d.val) (x.molten ω i h t ht) := by
  refine Eq.trans ?_ (plus_pre _ _ _ (x.line_ok h ht) (fun _ => x.lock ω i h ht))
  apply (x.depicts_smelt ω i h (ht.waitCmd d.nonneg)).shows.eq
  apply Depicts.shows
  refine depicts_single ω h _ {see (heat t) (-d.val) (x.cord r)} ?_ rfl
    (by rw [root_see]; exact x.cord_foot) ?_
  · change ⊥ ⊔ (x.line t).shift _ = _
    simp [line]
  · generalize d.val = D
    (suffices q0 : ∀ (capture : Frame) (i : capture.K.V) (capture_1 : Shape capture.g) (x : Bundle (Catalog.tokens capture.C) capture_1) {r : Voice capture_1} {t : Frame.Cmd capture r} (D : ℝ), ∃ u, Ties (Kiln.hear x r
       (some i) {{ target := { a := capture_1, r := r }, sensor := t, offset := -D, expr := Kiln.cord x r }}) u ∧ Kiln.glass x (some i) (Kiln.melted r (fun v => Test.shift (t v) (-D)) i 0) = Kiln.glass x (some i) u from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q11 := Input.shapes z
        let q24 := Input.Voices z a
        let q34 := Input.Cmd z r
        let q45 := claims (abc z)
        let q46 := medium r
        let q47 := see (heat t) (-D) (cord x r)
        have q52 := @see._proof_1 (abc z) q46 (heat t) (-D) (cord x r)
        let q68 := targets (abc z)
        have q77 := fun (q53 : ShelfModel.Stage) => have q75 := (fun (q54 : ShelfModel.Sample → Frame) (q55 : Rep q53 z.f q54) => have q73 := (fun (q56 : Reidx q53) (q57 : (i : ShelfModel.Sample) → Shape (q54 (q56.run i)).g)
          (q58 : Rep q56.stage a.val q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q54 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q55 q56) :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q57 q59 q58 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q60 :); have q72 := (fun (q62 : Reidx q56.stage)
          (q63 : (i : ShelfModel.Sample) → Voice (q57 (q62.run i))) (q64 : Rep q62.stage r q63) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q54 (q56.run (q62.run i)))
          (@Transfer.Prog.models_empty q62.stage) (Rep.reidx (Rep.reidx q55 q56) q62) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q57 (q62.run i)) q65
          (@Rep.reidx _ q11 _ a.val q57 q58 q62) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q24 _ r _ q63 q66 q64 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i =>
          letters (q54 (q56.run (q62.run i)))) (@Transfer.Prog.models_empty q62.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q65) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.Target) _ _ q69 :);
          have q71 := (@Transfer.Prog.fits q62.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => SocketType ρ.1.1.2) (fun ρ => { a := ρ.1.2, r := ρ.2 }) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) a.val) r) q68 (fun i => ⟨⟨⟨PUnit.unit, q54 (q56.run (q62.run i))⟩, q57 (q62.run i)⟩, q63 i⟩) q67 q70 :); (Transfer.doneBase q62.stage _ q71 :) :); (Transfer.discharge _ _ q24 _ _ q61 q72 :) :);
          (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q53 _ _ _ _ (@Transfer.Prog.models_push q53 (PUnit.{1}) _ q4 _ z.f _ q54 (@Transfer.Prog.models_empty q53) q55)) q73 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 2) Frame) q75 :)
        have q115 := fun (q80 : ShelfModel.Stage) => have q113 := (fun (q81 : ShelfModel.Sample → Frame) (q82 : Rep q80 z.f q81) => have q111 := (fun (q83 : Reidx q80) (q84 : (i : ShelfModel.Sample) → Shape (q81 (q83.run i)).g)
          (q85 : Rep q83.stage a.val q84) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q81 (q83.run i)) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx q82 q83) :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q84 q86 q85 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q87 :); have q110 := (fun (q89 : Reidx q83.stage)
          (q90 : (i : ShelfModel.Sample) → Voice (q84 (q89.run i))) (q91 : Rep q89.stage r q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q81 (q83.run (q89.run i)))
          (@Transfer.Prog.models_empty q89.stage) (Rep.reidx (Rep.reidx q82 q83) q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q84 (q89.run i)) q92
          (@Rep.reidx _ q11 _ a.val q84 q85 q89) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q24 _ r _ q90 q93 q91 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q94 :);
          have q109 := (fun (q96 : Reidx q89.stage) (q97 : (i : ShelfModel.Sample) → Frame.Cmd (q81 (q83.run (q89.run (q96.run i)))) (q90 (q96.run i))) (q98 : Rep q96.stage t q97) => have q99 := (Rep.reidx (Rep.reidx
          (Rep.reidx q82 q83) q89) q96 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q81 (q83.run (q89.run (q96.run i)))) (@Transfer.Prog.models_empty q96.stage) q99 :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q84 (q89.run (q96.run i))) q100 (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q84 q85 q89) q96) :);
          have q102 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q24 _ r _ (fun i => q90 (q96.run i)) q101 (Rep.reidx q91 q96) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q34 _ t _ q97 q102 q98 :);
          have q104 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters (q81 (q83.run (q89.run (q96.run i))))) (@Transfer.Prog.models_empty q96.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
          (abc._proof_1 z) _ q100) :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q102 :); have q106 := (@Transfer.Prog.models_push q96.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q68
          (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q46 (fun i => ⟨PUnit.unit, letters (q81 (q83.run (q89.run (q96.run i))))⟩) (fun i =>
          { a := q84 (q89.run (q96.run i)), r := q90 (q96.run i) }) q104 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2.Sensor ρ.2) _ _ q106 :); have q108 := (@Transfer.Prog.fits q96.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ => ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2)
          (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q34 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) r) t) (sensors q46) (fun i => ⟨⟨⟨⟨PUnit.unit, q81 (q83.run (q89.run (q96.run i)))⟩, q84 (q89.run (q96.run i))⟩, q90
          (q96.run i)⟩, q97 i⟩) q103 q107 :); (Transfer.doneBase q96.stage _ q108 :) :); (Transfer.discharge _ _ q34 _ _ q95 q109 :) :); (Transfer.discharge _ _ q24 _ _ q88 q110 :) :); (Transfer.discharge _ _ q11 _ _
          (@Transfer.Prog.rep_readType q80 _ _ _ _ (@Transfer.Prog.models_push q80 (PUnit.{1}) _ q4 _ z.f _ q81 (@Transfer.Prog.models_empty q80) q82)) q111 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 (Type 2) Frame) q113 :)
        have q158 := fun (q124 : ShelfModel.Stage) => have q156 := (fun (q125 : ShelfModel.Sample → Frame) (q126 : Rep q124 z.f q125) => have q154 := (fun (q127 : Reidx q124) (q128 : (i : ShelfModel.Sample) → Shape (q125 (q127.run i)).g)
          (q129 : Rep q127.stage a.val q128) => have q130 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q125 (q127.run i)) (@Transfer.Prog.models_empty q127.stage) (Rep.reidx q126 q127) :);
          have q131 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q128 q130 q129 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q131 :); have q153 := (fun
          (q133 : Reidx q127.stage) (q134 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q125 (q127.run (q133.run i))).C) (q128 (q133.run i))) (q135 : Rep q133.stage x q134) => have q136 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q125 (q127.run (q133.run i))) (@Transfer.Prog.models_empty q133.stage) (Rep.reidx (Rep.reidx q126 q127) q133) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i =>
          q128 (q133.run i)) q136 (@Rep.reidx _ q11 _ a.val q128 q129 q133) :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q137 :); have q152 := (fun (q139 : Reidx q133.stage) (q140 : (i : ShelfModel.Sample) → Voice
          (q128 (q133.run (q139.run i)))) (q141 : Rep q139.stage r q140) => have q142 := (Rep.reidx (Rep.reidx (Rep.reidx q126 q127) q133) q139 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q125
          (q127.run (q133.run (q139.run i)))) (@Transfer.Prog.models_empty q139.stage) q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q128 (q133.run (q139.run i))) q143
          (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q128 q129 q133) q139) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q134 (q139.run i)) q144
          (Rep.reidx q135 q139) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q24 _ r _ q140 q145 q141 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i => letters
          (q125 (q127.run (q133.run (q139.run i))))) (@Transfer.Prog.models_empty q139.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (abc._proof_1 z) _ q143) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _
          (@Transfer.Prog.models_push _ _ _ q24 _ r _ q140 q144 q141) :); have q149 := (@Transfer.Prog.models_push q139.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q68 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
          (fixed Alphabet) Transfer.Prog.empty (abc z)) q46 (fun i => ⟨PUnit.unit, letters (q125 (q127.run (q133.run (q139.run i))))⟩) (fun i => { a := q128 (q133.run (q139.run i)), r := q140 i }) q147 q148 :);
          have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Expr ρ.1.2 ρ.2) _ _ q149 :); have q151 := (@Transfer.Prog.fits q139.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ => Alphabet.Expr (letters ρ.1.1.1.2) { a := ρ.1.1.2, r := ρ.2 }) (fun ρ => Kiln.cord ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q24 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) r) (exprs q46) (fun i => ⟨⟨⟨⟨PUnit.unit, q125 (q127.run (q133.run (q139.run i)))⟩, q128 (q133.run (q139.run i))⟩, q134
          (q139.run i)⟩, q140 i⟩) q146 q150 :); (Transfer.doneBase q139.stage _ q151 :) :); (Transfer.discharge _ _ q24 _ _ q138 q152 :) :); (Transfer.discharge _ _ (batches a) _ _ q132 q153 :) :); (Transfer.discharge _ _ q11 _ _
          (@Transfer.Prog.rep_readType q124 _ _ _ _ (@Transfer.Prog.models_push q124 (PUnit.{1}) _ q4 _ z.f _ q125 (@Transfer.Prog.models_empty q124) q126)) q154 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q124 (Type 2) Frame) q156 :)
        have q217 := fun (q166 : ShelfModel.Stage) => have q215 := (fun (q167 : ShelfModel.Sample → Frame) (q168 : Rep q166 z.f q167) => have q213 := (fun (q169 : Reidx q166) (q170 : (i : ShelfModel.Sample) → Shape (q167 (q169.run i)).g)
          (q171 : Rep q169.stage a.val q170) => have q172 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q167 (q169.run i)) (@Transfer.Prog.models_empty q169.stage) (Rep.reidx q168 q169) :);
          have q173 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q170 q172 q171 :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q173 :); have q212 := (fun
          (q175 : Reidx q169.stage) (q176 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q167 (q169.run (q175.run i))).C) (q170 (q175.run i))) (q177 : Rep q175.stage x q176) => have q210 := (fun (q178 : Reidx q175.stage)
          (q179 : (i : ShelfModel.Sample) → (q167 (q169.run (q175.run (q178.run i)))).K.V) (q180 : Rep q178.stage i q179) => have q181 := (Rep.reidx (Rep.reidx (Rep.reidx q168 q169) q175) q178 :); have q182 := (Transfer.Prog.models_push _
          (fun ρ => Frame) q4 _ z.f _ (fun i => q167 (q169.run (q175.run (q178.run i)))) (@Transfer.Prog.models_empty q178.stage) q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q170
          (q175.run (q178.run i))) q182 (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q170 q171 q175) q178) :); have q184 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q183 :); have q209 := (fun (q185 : Reidx q178.stage)
          (q186 : (i : ShelfModel.Sample) → Voice (q170 (q175.run (q178.run (q185.run i))))) (q187 : Rep q185.stage r q186) => have q188 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q167 (q169.run (q175.run
          (q178.run (q185.run i))))) (@Transfer.Prog.models_empty q185.stage) (Rep.reidx q181 q185) :); have q189 := (Rep.reidx (@Rep.reidx _ q11 _ a.val _ (@Rep.reidx _ q11 _ a.val q170 q171 q175) q178) q185 :);
          have q190 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q170 (q175.run (q178.run (q185.run i)))) q188 q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ =>
          Voice ρ.2) q24 _ r _ q186 q190 q187 :); have q192 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q191 :); have q208 := (fun (q193 : Reidx q185.stage) (q194 : (i : ShelfModel.Sample) → Frame.Cmd (q167
          (q169.run (q175.run (q178.run (q185.run (q193.run i)))))) (q186 (q193.run i))) (q195 : Rep q193.stage (Input.waitCmd z t D) q194) => have q196 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q167 (q169.run
          (q175.run (q178.run (q185.run (q193.run i)))))) (@Transfer.Prog.models_empty q193.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q181 q185) q193) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _
          (fun i => q170 (q175.run (q178.run (q185.run (q193.run i))))) q196 (Rep.reidx q189 q193) :); have q198 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q176 q177 q178) q185) q193 :);
          have q199 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _ (fun i => q176 (q178.run (q185.run (q193.run i)))) q197 q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q179 (q185.run (q193.run i))) q199 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q179 q180 q185) q193) :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) q24 _ r _
          (fun i => q186 (q193.run i)) q200 (@Rep.reidx _ q24 _ r q186 q187 q193) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) q34 _ (Input.waitCmd z t D) _ q194 q201 q195 :);
          have q203 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q196 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q179 q180 q185) q193)) :);
          have q204 := (@Transfer.Prog.models_push q193.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i) (fun i => ⟨PUnit.unit, q167
          (q169.run (q175.run (q178.run (q185.run (q193.run i)))))⟩) (fun i => some (q179 (q185.run (q193.run i)))) q196 q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q170 (q175.run
          (q178.run (q185.run (q193.run i))))) q204 (Rep.reidx q189 q193) :); have q206 := (Transfer.Prog.rep_readType _ (fun ρ => Mold ρ.1.1.2 ρ.1.2 ρ.2) _ _ q205 :); have q207 := (@Transfer.Prog.fits q193.stage
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) × Frame.Cmd ρ.1.1.1.1.2 ρ.2) (fun ρ => Mold ρ.1.1.1.1.1.2 (some ρ.1.1.2) ρ.1.1.1.1.2)
          (fun ρ => Kiln.glass ρ.1.1.1.2 (some ρ.1.1.2) (Kiln.melted ρ.1.2 ρ.2 ρ.1.1.2 0)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) q34 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) (fun ρ => Voice ρ.1.1.2) q24 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ρ.1.1.2.K.V) (Input.loc z)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) i) r) (Input.waitCmd z t D)) (scenes (hot z i) a) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q167 (q169.run (q175.run (q178.run (q185.run
          (q193.run i)))))⟩, q170 (q175.run (q178.run (q185.run (q193.run i))))⟩, q176 (q178.run (q185.run (q193.run i)))⟩, q179 (q185.run (q193.run i))⟩, q186 (q193.run i)⟩, q194 i⟩) q202 q206 :);
          (Transfer.doneBase q193.stage _ q207 :) :); (Transfer.discharge _ _ q34 _ _ q192 q208 :) :); (Transfer.discharge _ _ q24 _ _ q184 q209 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q168 q169) q175))) q210 :) :); (Transfer.discharge _ _ (batches a) _ _ q174 q212 :) :);
          (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q166 _ _ _ _ (@Transfer.Prog.models_push q166 (PUnit.{1}) _ q4 _ z.f _ q167 (@Transfer.Prog.models_empty q166) q168)) q213 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q166 (Type 2) Frame) q215 :)
        have q241 := fun (q1 : ShelfModel.Stage) => have q239 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q237 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → (q2 (q5.run i)).K.V)
          (q7 : Rep q5.stage i q6) => have q235 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q5.run (q8.run i))).g) (q10 : Rep q8.stage a.val q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ q9 q12 q10 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) _ _ q13 :); have q234 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Bundle (Catalog.tokens (q2 (q5.run (q8.run
          (q15.run i)))).C) (q9 (q15.run i))) (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q5) q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run i)) q18 (@Rep.reidx _ q11 _ a.val q9 q10 q15) :);
          have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q19 :); have q233 := (fun (q21 : Reidx q15.stage) (q22 : (i : ShelfModel.Sample) → Voice (q9 (q15.run (q21.run i)))) (q23 : Rep q21.stage r q22) =>
          have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q15) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q21.run i)))))
          (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ q11 _ a.val q9 q10 q15) q21 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run
          (q21.run i))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q24 _ r _ q22 q28 q23 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q29 :); have q232 := (fun
          (q31 : Reidx q21.stage) (q32 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))) (q22 (q31.run i))) (q33 : Rep q31.stage t q32) => have q37 := (Rep.reidx (@Rep.reidx _ _ _ i _
          (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q6 q7 q8) q15) q21) q31 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q8.run (q15.run (q21.run (q31.run i))))))
          (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ z.f _ q25 q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ i _ (fun i => q6 (q8.run (q15.run (q21.run (q31.run i))))) q38 q37 :);
          have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hot._proof_1 z i) _ q39 :); have q41 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) (hot z i) (fun i => ⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))⟩) (fun i => some (q6 (q8.run (q15.run (q21.run (q31.run i)))))) q38 q40 :);
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q21.run (q31.run i)))) q41 (@Rep.reidx _ q11 _ a.val _ q27 q31) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Bundle
          (Catalog.tokens ρ.1.1.2.C) ρ.2) (batches a) _ x _ (fun i => q16 (q21.run (q31.run i))) q42 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q16 q17 q21) q31) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q24 _ r _
          (fun i => q22 (q31.run i)) q43 (Rep.reidx q23 q31) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (abc._proof_1 z) _ q38 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ (abc z) _ (fun i =>
          letters (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i))))))) (@Transfer.Prog.models_empty q31.stage) q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Alphabet.Claim ρ.2) _ _ q49 :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q45 _ (fun i => Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i))))))))
          (@Transfer.Prog.models_empty q31.stage) q50 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ (@Transfer.Prog.models_push _ _ _ q24 _ r _ _ (@Transfer.Prog.models_push _ _ _ q11 _ a.val _ _ q38
          (@Rep.reidx _ q11 _ a.val _ q27 q31)) (Rep.reidx q23 q31)) :); have q79 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q68 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
          (fixed Alphabet) Transfer.Prog.empty (abc z)) q46 (fun i => ⟨PUnit.unit, letters (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i))))))⟩) (fun i => { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }) q49 q78 :);
          have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ a.val _ (fun i => q9 (q15.run (q21.run (q31.run i)))) q38 (@Rep.reidx _ q11 _ a.val _ q27 q31) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
          Voice ρ.2) q24 _ r _ (fun i => q22 (q31.run i)) q116 (Rep.reidx q23 q31) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) q34 _ t _ q32 q117 q33 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q115) _ q118 :); have q120 := (@Transfer.Prog.models_push q31.stage ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors q46) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet)
          (fun ρ => ρ.2.Target) q68 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q46) (heat t) (fun i => ⟨⟨PUnit.unit, letters (q2 (q5.run (q8.run (q15.run (q21.run
          (q31.run i))))))⟩, { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }⟩) (fun i => q32 i) q79 q119 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) _ x _
          (fun i => q16 (q21.run (q31.run i))) q116 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q16 q17 q21) q31) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q24 _ r _ (fun i => q22 (q31.run i)) q159
          (Rep.reidx q23 q31) :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q158) _ q160 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V) (Input.loc z) _ i _ (fun i => q6 (q8.run (q15.run
          (q21.run (q31.run i))))) q159 q37 :); have q220 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) q24 _ r _ (fun i => q22 (q31.run i)) q219 (Rep.reidx q23 q31) :); have q230 := (fun (q35 : ShelfModel.Sample → ℝ)
          (q36 : Rep q31.stage D q35) => have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ D _ q35 (@Transfer.Prog.models_empty q31.stage) q36 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instNegHy._proof_1 ℝ Real.instNeg D) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-D) _ (fun i => -q35 i) q120 q122 :); have q162 := (@Transfer.Prog.models_push q31.stage
          ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2) × ℝ) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (exprs q46) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × ρ.1.2.Sensor ρ.2)
          (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => ρ.1.2.Sensor ρ.2) (sensors q46) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) q68
          (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty (abc z)) q46) (heat t)) (-D)) (cord x r) (fun i => ⟨⟨⟨⟨PUnit.unit, letters (q2 (q5.run (q8.run (q15.run (q21.run
          (q31.run i))))))⟩, { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }⟩, q32 i⟩, -q35 i⟩) (fun i => Kiln.cord (q16 (q21.run (q31.run i))) (q22 (q31.run i))) q123 q161 :);
          have q163 := (@Transfer.Prog.models_push q31.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q45 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) (GermKit.U.standard (Type 1)) Transfer.Prog.empty q45) q47 (fun i =>
          ⟨PUnit.unit, Alphabet.Claim (letters (q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))))⟩) (fun i =>
          { target := { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }, sensor := q32 i, offset := -q35 i, expr := Kiln.cord (q16 (q21.run (q31.run i))) (q22 (q31.run i)) }) q51
          (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q162) :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instSingletonEl._proof_1 q45 q47) _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Finset (Alphabet.Claim
          (letters ρ.1.1.1.1.2))) (HFinset q45) _ ({q47}) _ (fun i => {{ target := { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }, sensor := q32 i, offset := -q35 i, expr := Kiln.cord (q16 (q21.run (q31.run i))) (q22
          (q31.run i)) }}) q44 q164 :); have q218 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.waitCmd._proof_1 z a r t D) _ (@Transfer.Prog.models_push _ _ _ _ _ D _ q35 q118 q36) :); have q221 := (@Transfer.Prog.models_push q31.stage
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) × Voice ρ.1.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) q34 (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle (Catalog.tokens ρ.1.2.C) ρ.2) × ρ.1.1.2.K.V) (fun ρ => Voice ρ.1.1.2) q24 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Bundle
          (Catalog.tokens ρ.1.2.C) ρ.2) (fun ρ => ρ.1.1.2.K.V) (Input.loc z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.2.C) ρ.2) (batches a) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) a.val) x) i) r) (Input.waitCmd z t D) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q21.run
          (q31.run i)))))⟩, q9 (q15.run (q21.run (q31.run i)))⟩, q16 (q21.run (q31.run i))⟩, q6 (q8.run (q15.run (q21.run (q31.run i))))⟩, q22 (q31.run i)⟩) (fun i v => Test.shift (q32 i v) (-q35 i)) q220 q218 :);
          have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q217) _ q221 :); have q223 := (@Transfer.Prog.models_push q31.stage
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) × Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) (fun ρ =>
          Mold ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2) (scenes (hot z i) a) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) × Voice ρ.1.2) (fun ρ =>
          Finset (Alphabet.Claim (letters ρ.1.1.1.1.2))) (HFinset q45) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) × Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (fun ρ => Voice ρ.1.2) q24
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Shape ρ.1.2.g) (fun ρ => Bundle (Catalog.tokens ρ.1.1.2.C) ρ.2) (batches a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ =>
          Shape ρ.1.2.g) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (hot z i)) a.val) x) r) {q47}) (charm x
          (Input.waitCmd z t D) i) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q15.run (q21.run (q31.run i)))))⟩, some (q6 (q8.run (q15.run (q21.run (q31.run i)))))⟩, q9 (q15.run (q21.run (q31.run i)))⟩, q16 (q21.run (q31.run i))⟩, q22
          (q31.run i)⟩, {{ target := { a := q9 (q15.run (q21.run (q31.run i))), r := q22 (q31.run i) }, sensor := q32 i, offset := -q35 i, expr := Kiln.cord (q16 (q21.run (q31.run i))) (q22 (q31.run i)) }}⟩) (fun i => Kiln.glass (q16
          (q21.run (q31.run i))) (some (q6 (q8.run (q15.run (q21.run (q31.run i)))))) (Kiln.melted (q22 (q31.run i)) (fun v => Test.shift (q32 i v) (-q35 i)) (q6 (q8.run (q15.run (q21.run (q31.run i))))) 0)) q165 q222 :);
          have q224 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ u, Ties (Kiln.hear ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.2 ρ.1.2) u ∧ ρ.2 = Kiln.glass ρ.1.1.1.2 ρ.1.1.1.1.1.2 u) _ _ q223 :); have q228 := (fun (q225 : ShelfModel.Sample) =>
          let q226 := (q15.run (q21.run (q31.run q225)) :); (@q0 (q2 (q5.run (q8.run q226))) (q6 (q8.run q226)) (q9 q226) (q16 (q21.run (q31.run q225))) (q22 (q31.run q225)) (q32 q225) (q35 q225) :) :); (Transfer.doneBase q31.stage _
          (Transfer.finish _ _ q224 q228) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type ℝ) q230 :) :); (Transfer.discharge _ _ q34 _ _ q30 q232 :) :); (Transfer.discharge _ _ q24 _ _ q20 q233 :) :);
          (Transfer.discharge _ _ (batches a) _ _ q14 q234 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q235 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q237 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q239 :)
        exact Transfer.doneClose _ _ q241); clear x r t i molten_pre h ht D; intro capture i capture x r t D)
    refine ⟨_,?_,rfl⟩
    change Ties (Kiln.hear x r (some i) (Kiln.line x r t (-D))) _
    rw [Kiln.hear_line]
    simp [Kiln.melted,add_comm]
    exact .refl _
