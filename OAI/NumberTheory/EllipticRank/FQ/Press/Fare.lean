-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Rates
public import OAI.NumberTheory.EllipticRank.Inv.API.Scene

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

private theorem span {W : Type} {α : W → Type} {c : Ctx α} {K : Clock}
    {p : Db α K} {err} (h : p.Local c err) (v) (a) :
    |p.fare v (.step c a) - a * ∑ i, p.rate (c.slot i)| ≤ |a| * err := by
  let r := ∑ i, p.rate (c.slot i)
  have high (x) : p.fare none (.step c x) ≤ x * r + |x| * err := by
    obtain ⟨y,n,t⟩ : ∃ y, |y| ≤ 1 ∧ x = |x| * y := by
      rcases le_total 0 x with l|l
      · exact ⟨1,by simp,by simp [abs_of_nonneg l]⟩
      · exact ⟨-1,by simp,by simp [abs_of_nonpos l]⟩
    have u : p.fare none (.step c y) ≤ y * r + err := by
      rw [show y*r = ∑ i, y * p.rate (c.slot i) from Finset.mul_sum ..]
      exact h.upper fun _ => n
    conv_lhs => rw [t,h.fare_step _ _ (abs_nonneg x)]
    refine (mul_le_mul_of_nonneg_left u (abs_nonneg x)).trans ?_
    rw [mul_add, ← mul_assoc, ← t]
  have mix (x y z) (e : z = x+y) :
      p.fare v (.step c z) ≤ p.fare v (.step c x) + (y * r + |y| * err) :=
    (h.merge (Tape.step_stitch _ _ _ _ e.le)).trans (add_le_add le_rfl (high y))
  have l := mix a (-a) 0 (by simp)
  have u := mix 0 a a (by simp)
  have zz : p.fare v (.step c 0) = 0 := h.fare_zero _
  rw [abs_neg] at l
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {z : Input} {c d : Stage z} {v : Mode z} (ω : Oracle.Eye)

def tapes (c : Stage z) (v : Mode z) : Obj.{1} :=
  Transfer.Prog.readType ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Option (delta% (delta% ρ.1).2).K.V) (fun ρ => Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K
    (delta% ρ.2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Option (delta% (delta% ρ.1).2).K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
    (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) v)

/-- Starts and test for given context and mode. -/
abbrev Reel (c : Stage z) (v : Mode z) : Type 1 := tapes c v

namespace Reel

/-- All starts at `a`, empty test. -/
def step (c : Stage z) (v : Mode z) (a : ℝˢ) : Reel c v := Transfer.Prog.read ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × ℝ) (fun ρ => Tape
  (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Tape.step (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ =>
  Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) c) a) (tapes c v) (by
                                                               (set_option backward.isDefEq.respectTransparency false in
                                                                have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q24 := (fun (q4 : Reidx q1)
                                                                  (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q22 := (fun (q7 : ShelfModel.Sample → ℝ)
                                                                  (q8 : Rep q4.stage a q7) => have q20 := (fun (q9 : Reidx q4.stage) (q10 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q9.run i))).K.V) (q11 : Rep q9.stage v q10) =>
                                                                  have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx
                                                                  (Rep.reidx q3 q4) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q10 q12 q11 :); have q14 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q5 (q9.run i)) q13 (@Rep.reidx _ _ _ c q5 q6 q9) :);
                                                                  have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q7 (q9.run i)) q14 (Rep.reidx q8 q9) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q9.run i)) q12 (@Rep.reidx _ _ _ c q5 q6 q9) :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Option ρ.1.2.K.V) (modes z) _ v _ q10 q16 q11 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q17 :);
                                                                  have q19 := (@Transfer.Prog.fits q9.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Tape ρ.1.2
                                                                  (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape.step ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
                                                                  (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                                                                  (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                  (fixed Frame) Transfer.Prog.empty z.f) v) c) a) (tapes c v) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q9.run i))⟩, q10 i⟩, q5 (q9.run i)⟩, q7 (q9.run i)⟩) q15 q18 :);
                                                                  (Transfer.doneBase q9.stage _ q19 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                                  (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q22 :) :);
                                                                  (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                                  (@Transfer.Prog.models_empty q1) q3)) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q26 :)
                                                                exact Transfer.doneClose _ _ q28))
def reader (x : Reel c v) : Oracle.Read :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Option (delta% (delta% ρ.1).2).K.V) × Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K
    (delta% ρ.2))) (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare ((delta% (delta% (delta% (delta% ρ.1).1).1).2).reader.table w) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx
    (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Option (delta% (delta% ρ.1).2).K.V) (fun ρ => Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% ρ.2))) (tapes c v) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Option (delta% (delta% ρ.1).2).K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens
    (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) v) x) Oracle.Read (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
         (q6 : Rep q4.stage v q5) => have q26 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage c q8) => have q10 := (Transfer.Prog.models_push _
         (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
         (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q8 q10 q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ v q5 q6 q7) :);
         have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q12 :); have q25 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Tape (q8 (q14.run i)) (Clock.ports (q2 (q4.run (q7.run
         (q14.run i)))).K (q5 (q7.run (q14.run i))))) (q16 : Rep q14.stage x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i))))
         (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q8
         (q14.run i)) q17 (@Rep.reidx _ _ _ c q8 q9 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run i))) q18 (Rep.reidx (@Rep.reidx _ _ _ v q5 q6 q7) q14) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c v) _ x _ q15 q19 q16 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _
         (fun i => Oracle.World) (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std q14.stage Type Oracle.World) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q21
         (@Transfer.tr_std q14.stage Type ℝ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare
         (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q20 q23 :); (Transfer.doneBase q14.stage _ q24 :) :); (Transfer.discharge _ _ (tapes c v) _ _ q13 q25 :) :); (Transfer.discharge _ _ (contexts z) _ _
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q26 :) :); (Transfer.discharge _ _ (modes z) _ _
         (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q30 :)
       exact Transfer.doneClose _ _ q32))

/-- Gross price in residue. -/
def fare (x : Reel c v) : z.G.R := score z ω x.reader

theorem bounded (x : Reel c v) : Oracle.Bounded x.reader := by
  (suffices q0 : ∀ (F : Frame), ∀ {x6 : Ctx (Catalog.Sym (Catalog.tokens F.C))}, ∀ {x7 : Option F.K.V}, ∀ (x8 : Tape x6 (Clock.ports F.K x7)), @Exists ℝ (fun (b : ℝ) => ∀ (w : Oracle.World), @LE.le ℝ _
     (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((fun w => Db.fare (F.reader.table w) x7 x8) w)) b) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q72 := fun (q40 : ShelfModel.Stage) => have q70 := (fun (q41 : ShelfModel.Sample → Frame) (q42 : Rep q40 z.f q41) => have q68 := (fun (q43 : Reidx q40) (q44 : (i : ShelfModel.Sample) → Option (q41 (q43.run i)).K.V)
        (q45 : Rep q43.stage v q44) => have q66 := (fun (q46 : Reidx q43.stage) (q47 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q41 (q43.run (q46.run i))).C))) (q48 : Rep q46.stage c q47) =>
        have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q41 (q43.run (q46.run i))) (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q42 q43) q46) :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q47 q49 q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q44
        (q46.run i)) q50 (@Rep.reidx _ _ _ v q44 q45 q46) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q51 :); have q65 := (fun (q53 : Reidx q46.stage)
        (q54 : (i : ShelfModel.Sample) → Tape (q47 (q53.run i)) (Clock.ports (q41 (q43.run (q46.run (q53.run i)))).K (q44 (q46.run (q53.run i))))) (q55 : Rep q53.stage x q54) => have q56 := (Rep.reidx (Rep.reidx
        (Rep.reidx q42 q43) q46) q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q41 (q43.run (q46.run (q53.run i)))) (@Transfer.Prog.models_empty q53.stage) q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q47 (q53.run i)) q57 (@Rep.reidx _ _ _ c q47 q48 q53) :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q44 (q46.run (q53.run i))) q58 (Rep.reidx (@Rep.reidx _ _ _ v q44 q45 q46) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2))
        (tapes c v) _ x _ q54 q59 q55 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q53.stage)
        (@Transfer.tr_std q53.stage Type Oracle.World) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q61 (@Transfer.tr_std q53.stage Type ℝ) :);
        have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q60 q63 :);
        (Transfer.doneBase q53.stage _ q64 :) :); (Transfer.discharge _ _ (tapes c v) _ _ q52 q65 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q40 _ _ z.f q41 q42 q43))) q66 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q40 _ _ _ _ (@Transfer.Prog.models_push q40 (PUnit.{1}) _ _ _ z.f _ q41
        (@Transfer.Prog.models_empty q40) q42)) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type 2) Frame) q70 :)
      have q104 := fun (q1 : ShelfModel.Stage) => have q102 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q100 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q98 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run i))).C))) (q8 : Rep q6.stage c q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ q9 :); have q97 := (fun
        (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q6.run (q11.run i)))).K.V) (q13 : Rep q11.stage v q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
        (q4.run (q6.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) _ c _ (fun i => q7 (q11.run i)) q14 (@Rep.reidx _ _ _ c q7 q8 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q16 :); have q96 := (fun (q18 : Reidx q11.stage) (q19 : (i : ShelfModel.Sample) → Tape (q7 (q11.run (q18.run i))) (Clock.ports (q2 (q4.run (q6.run (q11.run (q18.run i))))).K (q12
        (q18.run i)))) (q20 : Rep q18.stage x q19) => have q90 := (fun (q21 : Obj.El (fixed ℝ)) (q22 : Reidx q18.stage) (q23 : ShelfModel.Sample → ℝ) (q24 : Rep q22.stage q21 q23) =>
        have q88 : (∀ (q25 : Obj.El Oracle.Worlds) (q26 : Reidx q22.stage) (q27 : ShelfModel.Sample → Oracle.World), Rep q26.stage (α := fun (i : ShelfModel.Sample) => Oracle.World) q25 q27 → Transfer.Tr q26.stage (Transfer.Prog.readProp
          ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) (fixed ℝ) Transfer.Prog.empty |ieval (reader x) q25|) q21)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ)
          (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q11.run (q18.run (q22.run
          (q26.run i))))))).C)) (Reader.table (E := (q2 (q4.run (q6.run (q11.run (q18.run (q22.run (q26.run i))))))).extra) (book := (q2 (q4.run (q6.run (q11.run (q18.run (q22.run (q26.run i))))))).book) (q2 (q4.run (q6.run (q11.run
          (q18.run (q22.run (q26.run i))))))).reader (q27 i)) (q12 (q18.run (q22.run (q26.run i)))) (q19 (q22.run (q26.run i)))|) (q23 (q26.run i)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Db.fare (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q11.run (q18.run (q22.run (q26.run i))))))).C)) (Reader.table (E := (q2 (q4.run (q6.run (q11.run
          (q18.run (q22.run (q26.run i))))))).extra) (book := (q2 (q4.run (q6.run (q11.run (q18.run (q22.run (q26.run i))))))).book) (q2 (q4.run (q6.run (q11.run (q18.run (q22.run (q26.run i))))))).reader (q27 i)) (q12 (q18.run (q22.run
          (q26.run i)))) (q19 (q22.run (q26.run i)))|) (q23 (q26.run i))) : ℝ)) := (fun (q25 : Obj.El Oracle.Worlds) (q26 : Reidx q22.stage) (q27 : ShelfModel.Sample → Oracle.World) (q28 : Rep q26.stage q25 q27) => let q29 := (ieval
        (reader x) q25 :); have q30 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q29 :); have q38 := (fun (q31 : ShelfModel.Stage) => have q36 := (fun (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q31 q29 q32) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q29 _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q34
        (@Transfer.tr_std q31 Type ℝ) :); (Transfer.doneBase q31 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℝ) q36 :) :); have q39 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (reader x) q25 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run (q18.run (q22.run (q26.run i))))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.f _
        (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) q18) q22) q26) :); have q74 := (Rep.reidx (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q7 q8 q11) q18) q22) q26 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q11.run (q18.run (q22.run (q26.run i))))) q73 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q12 (q18.run (q22.run (q26.run i)))) q75 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q12 q13 q18) q22) q26) :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
        Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c v) _ x _ (fun i => q19 (q22.run (q26.run i))) q76 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q19 q20 q22) q26) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q72) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q26.stage)
        (@Transfer.tr_std q26.stage Type Oracle.World) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q79 (@Transfer.tr_std q26.stage Type ℝ) :);
        have q81 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (reader x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q11.run (q18.run
        (q22.run (q26.run i))))))).reader.table w) (q12 (q18.run (q22.run (q26.run i)))) (q19 (q22.run (q26.run i)))) q80 q78 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q25 _ q27 q81 q28 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q29 _ (fun i => Db.fare ((q2 (q4.run (q6.run (q11.run (q18.run (q22.run (q26.run i))))))).reader.table (q27 i)) (q12 (q18.run (q22.run (q26.run i)))) (q19 (q22.run
        (q26.run i)))) (@Transfer.Prog.models_empty q26.stage) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q82) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q83 :); have q85 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (|q29|) _ (fun i => |Db.fare ((q2 (q4.run (q6.run (q11.run (q18.run (q22.run (q26.run i))))))).reader.table (q27 i)) (q12 (q18.run (q22.run (q26.run i)))) (q19 (q22.run (q26.run i)))|)
        (@Transfer.Prog.models_empty q26.stage) (Transfer.rep_rewrite _ _ _ q30 _ _ q84) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q21 _ (fun i => q23 (q26.run i)) q85 (Rep.reidx q24 q26) :);
        (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q86 :) :); (@Transfer.tr_all q22.stage Oracle.Worlds (fun i => Oracle.World) (fun w => |ieval (reader x) w| ≤ q21) (fun i w => |Db.fare ((q2 (q4.run (q6.run (q11.run (q18.run
        (q22.run i)))))).reader.table w) (q12 (q18.run (q22.run i))) (q19 (q22.run i))| ≤ q23 i) (@Transfer.tr_std q22.stage Type Oracle.World) q88 :) :); have q91 := (Transfer.tr_ex _ _ (fun b => ∀ (w : Obj.El Oracle.Worlds), |ieval
        (reader x) w| ≤ b) (fun i b => ∀ (w : Oracle.World), |Db.fare ((q2 (q4.run (q6.run (q11.run (q18.run i))))).reader.table w) (q12 (q18.run i)) (q19 i)| ≤ b) (@Transfer.tr_std q18.stage Type ℝ) q90 :); have q94 := (fun
        (q92 : ShelfModel.Sample) => @q0 (q2 (q4.run (q6.run (q11.run (q18.run q92))))) (q7 (q11.run (q18.run q92))) (q12 (q18.run q92)) (q19 q92) :); have q95 := (Transfer.finish (Oracle.Bounded (reader x)) _ q91 q94 :);
        (Transfer.doneBase q18.stage _ q95 :) :); (Transfer.discharge _ _ (tapes c v) _ _ q17 q96 :) :); (Transfer.discharge _ _ (modes z) _ _ q10 q97 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q98 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q100 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q102 :)
      exact Transfer.doneClose _ _ q104); clear c v bounded x; intro F c v x); exact F.reader.quote_capped _

set_option maxHeartbeats 4000000 in
theorem reads_step (h : c.Sound) (v) {a} (ha : z.G.Mod a) :
    Reads z ω (step c v a).reader (z.G.res a * c.rate ω) := by
  refine ((h.rate_reads ω).mul ha).pull (bounded _) h.on ?_
  intro w hw
  have g :
      |(step c v a).reader w - (a • c.rateRead) w| ≤ |a| * z.M⁻¹ := by
    (suffices q0 : ∀ (F : Frame), ∀ {x11 : Ctx (Catalog.Sym (Catalog.tokens F.C))}, ∀ (x12 : Oracle.World), (Window F x11 x12) → ∀ (x14 : Option F.K.V), ∀ {x15 : ℝ}, @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((fun w =>
       Db.fare (F.reader.table w) x14 (Tape.step x11 x15)) x12 - (x15 • fun w => ∑ i, Db.rate (F.reader.table w) (x11.slot i)) x12)) (@HMul.hMul ℝ ℝ ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x15) ((Nat.cast F.s.M)⁻¹)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q9 := contexts z
        let q21 := modes z
        let q24 := fixed ℝ
        let q28 := step c v a
        let q29 := ieval (reader q28) w
        let q30 := ieval (a • Stage.rateRead c) w
        let q31 := q29 - q30
        have q36 := fun (q25 : ShelfModel.Stage) => have q34 := (fun (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q25 q31 q26) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q31 _ q26 (@Transfer.Prog.models_empty q25) q27 :);
          have q33 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q24 _ q32 (@Transfer.tr_std q25 Type ℝ) :); (Transfer.doneBase q25 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 Type ℝ) q34 :)
        have q69 := fun (q37 : ShelfModel.Stage) => have q67 := (fun (q38 : ShelfModel.Sample → Frame) (q39 : Rep q37 z.f q38) => have q65 := (fun (q40 : Reidx q37) (q41 : (i : ShelfModel.Sample) → Option (q38 (q40.run i)).K.V)
          (q42 : Rep q40.stage v q41) => have q63 := (fun (q43 : Reidx q40.stage) (q44 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q38 (q40.run (q43.run i))).C))) (q45 : Rep q43.stage c q44) =>
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q38 (q40.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q39 q40) q43) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ q44 q46 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q21 _ v _ (fun i => q41 (q43.run i)) q47
          (@Rep.reidx _ q21 _ v q41 q42 q43) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q48 :); have q62 := (fun (q50 : Reidx q43.stage) (q51 : (i : ShelfModel.Sample) → Tape (q44
          (q50.run i)) (Clock.ports (q38 (q40.run (q43.run (q50.run i)))).K (q41 (q43.run (q50.run i))))) (q52 : Rep q50.stage q28 q51) => have q53 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q40) q43) q50 :);
          have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q38 (q40.run (q43.run (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q44 (q50.run i)) q54 (@Rep.reidx _ q9 _ c q44 q45 q50) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q21 _ v _ (fun i => q41 (q43.run
          (q50.run i))) q55 (Rep.reidx (@Rep.reidx _ q21 _ v q41 q42 q43) q50) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c v) _ q28 _ q51 q56 q52 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q50.stage) (@Transfer.tr_std q50.stage Type Oracle.World) :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => ℝ) q58 (@Transfer.tr_std q50.stage Type ℝ) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q59 :);
          have q61 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q57 q60 :); (Transfer.doneBase q50.stage _ q61 :) :); (Transfer.discharge _ _
          (tapes c v) _ _ q49 q62 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q37 _ _ z.f q38 q39 q40))) q63 :) :); (Transfer.discharge _ _ q21 _ _ (@Transfer.Prog.rep_readType q37 _ _ _ _ (@Transfer.Prog.models_push q37 (PUnit.{1}) _ _ _ z.f _ q38
          (@Transfer.Prog.models_empty q37) q39)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 2) Frame) q67 :)
        have q101 := fun (q74 : ShelfModel.Stage) => have q99 := (fun (q75 : ShelfModel.Sample → Frame) (q76 : Rep q74 z.f q75) => have q97 := (fun (q77 : Reidx q74) (q78 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q75
          (q77.run i)).C))) (q79 : Rep q77.stage c q78) => have q95 := (fun (q80 : ShelfModel.Sample → ℝ) (q81 : Rep q77.stage a q80) => have q93 := (fun (q82 : Reidx q77.stage) (q83 : (i : ShelfModel.Sample) → Option (q75 (q77.run
          (q82.run i))).K.V) (q84 : Rep q82.stage v q83) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q75 (q77.run (q82.run i))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx
          (Rep.reidx q76 q77) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q21 _ v _ q83 q85 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _
          (fun i => q78 (q82.run i)) q86 (@Rep.reidx _ q9 _ c q78 q79 q82) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ a _ (fun i => q80 (q82.run i)) q87 (Rep.reidx q81 q82) :); have q89 := (Transfer.Prog.models_push _
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q78 (q82.run i)) q85 (@Rep.reidx _ q9 _ c q78 q79 q82) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q21 _ v _ q83 q89 q84 :);
          have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q90 :); have q92 := (@Transfer.Prog.fits q82.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape.step ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q24 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) a) (tapes c v) (fun i => ⟨⟨⟨⟨PUnit.unit, q75 (q77.run (q82.run i))⟩, q83 i⟩, q78 (q82.run i)⟩, q80
          (q82.run i)⟩) q88 q91 :); (Transfer.doneBase q82.stage _ q92 :) :); (Transfer.discharge _ _ q21 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q74 _ _ z.f q75 q76 q77))) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77.stage Type ℝ) q95 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q74 _ _ _ _
          (@Transfer.Prog.models_push q74 (PUnit.{1}) _ _ _ z.f _ q75 (@Transfer.Prog.models_empty q74) q76)) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 (Type 2) Frame) q99 :)
        have q114 := @ieval._proof_1 Oracle.Worlds q24 (a • Stage.rateRead c) w
        have q115 := @instSMulHyElArrFixed._proof_1 Oracle.Worlds ℝ ℝ instSMulOfMul a (Stage.rateRead c)
        have q127 := @instMulHy._proof_1 ℝ Real.instMul (|a|) ((Input.M z)⁻¹)
        have q128 := @internal_abs ℝ Real.linearOrder Real.instAddGroup a
        have q136 := fun (q129 : ShelfModel.Stage) => have q134 := (fun (q130 : ShelfModel.Sample → ℝ) (q131 : Rep q129 a q130) => have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ a _ q130
          (@Transfer.Prog.models_empty q129) q131 :); have q133 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q24 _ q132 (@Transfer.tr_std q129 Type ℝ) :); (Transfer.doneBase q129 _ q133 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q129 Type ℝ) q134 :)
        have q163 := fun (q1 : ShelfModel.Stage) => have q161 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q159 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q157 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run i))).C))) (q8 : Rep q6.stage c q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q9 _ c _ q7 q12 q8 :); have q155 := (fun (q10 : ShelfModel.Sample → Oracle.World) (q11 : Rep q6.stage w q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
          Oracle.World) Oracle.Worlds _ w _ q10 q13 q11 :); have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q14 :); have q154 := (fun (q16 : Reidx q6.stage) (q17 : ∀ (i : ShelfModel.Sample), Window (q2
          (q4.run (q6.run (q16.run i)))) (q7 (q16.run i)) (q10 (q16.run i))) => have q152 := (fun (q18 : Reidx q16.stage) (q19 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q6.run (q16.run (q18.run i))))).K.V)
          (q20 : Rep q18.stage v q19) => have q70 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q16) q18 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q16.run
          (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9 _ c _ (fun i => q7 (q16.run (q18.run i))) q71 (Rep.reidx
          (@Rep.reidx _ q9 _ c q7 q8 q16) q18) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q21 _ v _ q19 q72 q20 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q21 _ v _ q19 q71 q20 :);
          have q103 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q9 _ c _ (fun i => q7 (q16.run (q18.run i))) q102 (Rep.reidx (@Rep.reidx _ q9 _ c q7 q8 q16) q18) :);
          have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type Oracle.World) :);
          have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q24 _ (fun i => ℝ) q108 (@Transfer.tr_std q18.stage Type ℝ) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Stage.rateRead._proof_1 z c) _ q72 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q71 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (Input.M z) _ (fun i => Nat.cast (q2 (q4.run
          (q6.run (q16.run (q18.run i))))).s.M) (@Transfer.Prog.models_empty q18.stage) q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ q141 :); have q150 := (fun
          (q22 : ShelfModel.Sample → ℝ) (q23 : Rep q18.stage a q22) => have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ a _ q22 q103 q23 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ q104 :);
          have q106 := (@Transfer.Prog.models_push q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c v)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q9
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) v) q28 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q16.run (q18.run i))))⟩, q7 (q16.run (q18.run i))⟩, q19 i⟩) (fun i => Tape.step (q7
          (q16.run (q18.run i))) (q22 i)) q73 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q69) _ q106 :); have q110 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr Oracle.Worlds q24) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q24) (reader q28) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q16.run (q18.run i))))).reader.table w) (q19 i) (Tape.step (q7
          (q16.run (q18.run i))) (q22 i))) q109 q107 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ w _ (fun i => q10 (q16.run (q18.run i))) q110 (Rep.reidx (Rep.reidx q11 q16) q18) :);
          have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q24 (reader q28) w) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q29 _ (fun i => Db.fare ((q2 (q4.run (q6.run (q16.run
          (q18.run i))))).reader.table (q10 (q16.run (q18.run i)))) (q19 i) (Tape.step (q7 (q16.run (q18.run i))) (q22 i))) (@Transfer.Prog.models_empty q18.stage) q112 :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q24 _ a _ q22 q108 q23 :); have q118 := (@Transfer.Prog.models_push q18.stage ((_ : (_ : PUnit.{1}) × Type) × ℝ) (fun ρ => ρ.1.2 → ℝ) (Arr Oracle.Worlds q24) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℝ) q24
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) a) (Stage.rateRead c) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, q22 i⟩) (fun i w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run
          (q16.run (q18.run i))))).reader.table w) ((q7 (q16.run (q18.run i))).slot i_1)) q117 q116 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q24) _ (a • Stage.rateRead c) _ (fun i =>
          q22 i • fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q16.run (q18.run i))))).reader.table w) ((q7 (q16.run (q18.run i))).slot i_1)) q109 (Transfer.Prog.rep_read _ _ _ _ _ q115 _ q118) :); have q120 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) Oracle.Worlds _ w _ (fun i => q10 (q16.run (q18.run i))) q119 (Rep.reidx (Rep.reidx q11 q16) q18) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q30 _ (fun i => (q22 i • fun w => ∑ i_1, Db.rate
          ((q2 (q4.run (q6.run (q16.run (q18.run i))))).reader.table w) ((q7 (q16.run (q18.run i))).slot i_1)) (q10 (q16.run (q18.run i)))) q113 (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q120) :);
          have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q29 q30) _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ q31 _ (fun i => Db.fare ((q2 (q4.run (q6.run (q16.run
          (q18.run i))))).reader.table (q10 (q16.run (q18.run i)))) (q19 i) (Tape.step (q7 (q16.run (q18.run i))) (q22 i)) - (q22 i • fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q16.run (q18.run i))))).reader.table w) ((q7 (q16.run
          (q18.run i))).slot i_1)) (q10 (q16.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q123 :); have q125 := (Transfer.rep_rewrite _ _ _
          (@internal_abs ℝ _ _ _) _ _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (|q31|) _ (fun i => |Db.fare ((q2 (q4.run (q6.run (q16.run (q18.run i))))).reader.table (q10 (q16.run (q18.run i)))) (q19 i)
          (Tape.step (q7 (q16.run (q18.run i))) (q22 i)) - (q22 i • fun w => ∑ i_1, Db.rate ((q2 (q4.run (q6.run (q16.run (q18.run i))))).reader.table w) ((q7 (q16.run (q18.run i))).slot i_1)) (q10 (q16.run (q18.run i)))|)
          (@Transfer.Prog.models_empty q18.stage) q125 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ a _ q22 (@Transfer.Prog.models_empty q18.stage) q23 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q136) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ (|a|) _ (fun i => |q22 i|) (@Transfer.Prog.models_empty q18.stage) (Transfer.rep_rewrite _ _ _ q128 _ _ q138) :);
          have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q4.run (q6.run (q16.run (q18.run i))))).s.M)⁻¹) q139 q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q24 _
          (|a| * (Input.M z)⁻¹) _ (fun i => |q22 i| * (Nat.cast (q2 (q4.run (q6.run (q16.run (q18.run i))))).s.M)⁻¹) q126 (Transfer.Prog.rep_read _ _ _ _ _ q127 _ q143) :); have q145 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q144 :); have q148 := (fun (q146 : ShelfModel.Sample) => @q0 _ _ _ (q17 (q18.run q146)) (q19 q146) (q22 q146) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q145 q148) :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℝ) q150 :) :); (Transfer.discharge _ _ q21 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q6) q16))) q152 :) :); (Transfer.dischargeProof _ _ _ hw _ q15 q154 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q6.stage Type Oracle.World) q155 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q157 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q161 :)
        exact Transfer.doneClose _ _ q163); clear c reads_step h v a ha w hw; intro F c w hw v a); exact span hw.db _ _
  have : (step c v a).reader w - (a • c.rateRead) w =ₐ[z.G.v] 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := Scale.v z.G
                                                                       let q3 := ieval (reader (step c v a)) w - ieval (a • Stage.rateRead c) w
                                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                       let q7 := Tropic.Step.two q6
                                                                       let q8 := q3 - 0
                                                                       let q9 := (Input.M z)⁻¹
                                                                       let q10 := |a| * q9
                                                                       let q12 := Tropic.Step.one q6
                                                                       have q16 := fun (q14 : Tropic.Good q6 false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q14)
                                                                       let q19 := |q3|
                                                                       let q20 := Tropic.Op.sub q6 q19 q10
                                                                       let q21 := Input.Gbig z
                                                                       let q22 := Tropic.Op.sub q6 |a| a
                                                                       let q23 := Tropic.Op.neg q6 a
                                                                       let q24 := Tropic.Op.sub q6 |a| q23
                                                                       let q25 := Tropic.Op.sub q6 q19 (Tropic.Op.neg q6 q3)
                                                                       let q26 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q8) (Tropic.fork q6 2
                                                                                                          (fun h => q20) fun h => q12)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q21) fun h => a) (Tropic.fork q6 6 (fun h => Input.M z)
                                                                                                          (Tropic.fork q6 7 (fun h => q9) fun h => |a|)))) (Tropic.fork q6 13 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h =>
                                                                         Tropic.Op.sub q6 q21 (Input.M z)) fun h => q22) (Tropic.fork q6 11 (fun h => q23) (Tropic.fork q6 12 (fun h => Tropic.Step.zero q6) fun h => q24))) (Tropic.fork q6 15
                                                                         (Tropic.fork q6 14 (fun h => Tropic.Op.neg q6 q3) fun h => q3) (Tropic.fork q6 16 (fun h => Tropic.Op.sub q6 q19 q3) (Tropic.fork q6 17 (fun h => q19) fun h =>
                                                                         q25)))) }
                                                                       have q27 := Tropic.spot_intro q6 q26 14 (Tropic.Op.neg q6 q3) 23 rfl rfl
                                                                       have q28 := Tropic.spot_intro q6 q26 12 (Tropic.Step.zero q6) 23 rfl rfl
                                                                       have q29 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro q6 q26 15 q3 23 rfl rfl) _ _ q28 (Tropic.Op.negRow q6 q3)
                                                                       have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 16 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q26 15 q3 23 rfl rfl) q19 _
                                                                         (@Tropic.spot_intro q6 q26 17 q19 23 rfl rfl) (@Tropic.Op.subRow q6 q19 q3))
                                                                       have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q25 _ (@Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) _ _ q27 q19 _
                                                                         (@Tropic.spot_intro q6 q26 17 q19 23 rfl rfl) (@Tropic.Op.subRow q6 q19 _))) _ (@Tropic.Lin.rzTimes q6 q26 _ (@Tropic.Lin.radd q6 q26 q20 _
                                                                         (@Tropic.spot_intro q6 q26 2 q20 23 rfl rfl) q10 _ (@Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) q19 _ (@Tropic.spot_intro q6 q26 17 q19 23 rfl rfl)
                                                                         (@Tropic.Op.subRow q6 q19 q10)) 2)
                                                                       have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30) _ q31
                                                                       have q33 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                                       have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q28 (Tropic.Step.of_zero _ _ false q33)
                                                                       have q35 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q32) (Tropic.Pack.spot (Nat.pow 23 12)) q34
                                                                       have q36 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) (@Tropic.Op.maxY q6 q3 _)
                                                                       have q37 := @Iff.mp _ (Tropic.Good q6 true true q20) (Tropic.Op.leSub q6 q19 q10) g
                                                                       have q38 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q26 2 q20 23 rfl rfl) q37
                                                                       have q39 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q38 2
                                                                       have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) q36 _ q39
                                                                       have q41 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q6 q26 16 _ 23 rfl rfl) (@Tropic.Op.maxX q6 q3 _)
                                                                       have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q41 _ q40
                                                                       have q44 := fun (q18 : ¬Tropic.Good q6 true false q10) => Tropic.Lin.finish q6 q26 true q10 false (Tropic.Pack.spot (Nat.pow 23 0))
                                                                         (@Tropic.spot_intro q6 _ 0 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 23 17))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 17)))) 2))) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 23 18)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q42) 1
                                                                         (@Tropic.checked q6 q26 _ 23 rfl rfl) q18
                                                                       have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q26 13 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 11 q23 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 8
                                                                         (|a|) 23 rfl rfl) (Tropic.Op.subRow q6 (|a|) q23)
                                                                       have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q23 _ (@Tropic.spot_intro q6 q26 11 q23 23 rfl rfl) a _
                                                                         (@Tropic.spot_intro q6 q26 5 a 23 rfl rfl) _ _ q28 (@Tropic.Op.negRow q6 a))) _ q46
                                                                       have q48 := Tropic.Lin.ofZero q6 q26 true (|a|) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
                                                                         (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                                                                         (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) q47
                                                                       have q49 := Tropic.Lin.ofGood q6 q26 true (|a|) true (Tropic.Step.zero q6) (Tropic.Pack.spot (Nat.pow 23 12)) q28 (Tropic.Step.of_zero _ _ true q33)
                                                                       have q50 := Tropic.Lin.plus _ _ _ _ _ q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q49
                                                                       have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q21 q12) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                                                                       have q58 := Tropic.spot_intro q6 q26 6 (Input.M z) 23 rfl rfl
                                                                       have q60 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q21 (Input.M z))) (Tropic.Op.leSub q6 q21 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                                                                       have q61 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q6 q26 9 _ 23 rfl rfl) q60
                                                                       have q66 := fun (q64 : Tropic.Good q6 true true q21) => have q65 := (Tropic.Step.sign_zero q6 q21 (@And.left _ _ (@Input.g_size z)) q64 :);
                                                                         (Tropic.Step.cmp_z _ _ _ _ q52 q65 :)
                                                                       have q68 := fun (q59 : ¬Tropic.Promo q6 true q21 (Input.M z)) => have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q58 q59) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _
                                                                         (@Tropic.Lin.ofZero q6 q26 _ q21 _ (@Tropic.Lin.radd q6 q26 _ _ (@Tropic.spot_intro q6 q26 9 _ 23 rfl rfl) _ _ q58 q21 _ (Tropic.spot_intro q6 q26 4 q21 23 rfl rfl)
                                                                         (@Tropic.Op.subRow q6 q21 _))) _ q62 :); (Tropic.Lin.finish q6 q26 true q21 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q6 q26 4 q21 23 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) q63 0 (@Tropic.checked q6 q26 _ 23 rfl rfl) q66 :)
                                                                       have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
                                                                       have q70 := Tropic.Step.cmp_link _ q7 _ _ q69 (Tropic.Step.cmp_z _ _ _ _ q52)
                                                                       have q71 := Tropic.Mag.ofInv _ _ _ _ q58 _ _ (Tropic.spot_intro q6 q26 7 q9 23 rfl rfl) rfl q70
                                                                       have q72 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q71)
                                                                       have q74 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q26 4 q21 23 rfl rfl) _ _ q58 q69 (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q6 q2)
                                                                       have q81 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q26 10 q22 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 8
                                                                         (|a|) 23 rfl rfl) (Tropic.Op.subRow q6 (|a|) a)
                                                                       have q82 := Tropic.Lin.ofZero q6 q26 false (|a|) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
                                                                         (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Lin.rzNeg _ _ _ q81)
                                                                       have q101 := fun (q99 : ¬Tropic.Good q6 true false q9) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q68) (@Iff.mp _ _
                                                                         (@Tropic.Step.inv_good q6 _ q9 rfl _ _) (@Tropic.Step.sign_cover q6 q9 q99))
                                                                       have q106 := Tropic.Lin.ofGood _ _ true q20 false _ _ (Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) (@Tropic.Op.maxY q6 q3 _)
                                                                       have q110 := Tropic.Lin.ofGood _ _ true q20 false _ _ (@Tropic.spot_intro q6 q26 16 _ 23 rfl rfl) (@Tropic.Op.maxX q6 q3 _)
                                                                       have q112 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ q28 (Tropic.Step.of_zero _ _ false q33)
                                                                       have q113 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q20 _ q32) (Tropic.Pack.spot (Nat.pow 23 12)) q112
                                                                       have q116 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q8 _ (Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) _ _ q28 q3 _
                                                                         (Tropic.spot_intro q6 q26 15 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ (@Tropic.Lin.rzNeg q6 q26 _ q29)
                                                                       have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q26 q25 _ (Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) _ _ q27 q19 _
                                                                         (@Tropic.spot_intro q6 q26 17 q19 23 rfl rfl) (@Tropic.Op.subRow q6 q19 _)) _ (@Tropic.Lin.rzNeg q6 q26 _ (@Tropic.Lin.radd q6 q26 q20 _
                                                                         (Tropic.spot_intro q6 q26 2 q20 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) q19 _ (@Tropic.spot_intro q6 q26 17 q19 23 rfl rfl)
                                                                         (@Tropic.Op.subRow q6 q19 q10)))
                                                                       have q118 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzPlus _ _ _ q116 _ q117)
                                                                       have q128 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q6 q26 2 q20 23 rfl rfl) q37
                                                                       have q129 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q128 2
                                                                       have q130 := Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro q6 q26 16 _ 23 rfl rfl) (@Tropic.Op.maxX q6 q3 _)
                                                                       have q132 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ q28 (Tropic.Step.of_zero _ _ false q33)
                                                                       have q133 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ q25 _ q32) (Tropic.Pack.spot (Nat.pow 23 12)) q132
                                                                       have q185 := fun (q1 : ¬AlmostEq q2 q3 0) => have q13 := (fun (q11 : ¬Tropic.Cmp q6 q2 q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q11) :);
                                                                         have q17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) q16 :); have q104 := (fun (q4 : Tropic.Cmp q6 q7 q8 q10) => have q55 := (fun
                                                                         (q53 : Tropic.Good q6 false false |a|) => Tropic.Step.cmp_link _ _ _ _ q4 q17 (Tropic.Step.prod_left q6 (|a|) q9 q10 rfl q53) :); have q75 := (Tropic.Mag.plus _ _ _ _
                                                                         (@Tropic.Mag.ofUnit q6 q26 q2 _ (@Tropic.Mag.ofMul q6 q26 _ _ (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q26 7 q9 23 rfl rfl) q10 _
                                                                         (@Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q7 q8 q10 q4 q17))) _ q74 :); have q78 := (fun (q51 : Tropic.Promo q6 false |a| a) =>
                                                                         have q56 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q51) q55 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) ha q56 (Tropic.Mag.rootMark q6 q2) :); have q73 := (Tropic.Mag.plus _ _ _ _
                                                                         (@Tropic.Mag.plus q6 q26 q2 _ (@Tropic.Mag.ofUnit q6 q26 q2 _ (@Tropic.Mag.ofOne q6 q26 _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl))) _
                                                                         (@Tropic.Mag.weak q6 q26 q2 q2 q12 _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) q8 _ (@Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) (Classical.byContradiction q13) q16
                                                                         (@Tropic.Mag.rootMark q6 q2))) _ (Tropic.Mag.plus _ _ _ _ q57 _ q72) :); have q76 := (Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.plus q6 q26 q2 _
                                                                         (@Tropic.Mag.weak q6 q26 q2 q7 q8 _ (@Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) q10 _ (@Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) q4 q17 (Tropic.Mag.twoMark q6 q2)) _
                                                                         (@Tropic.Mag.weak q6 q26 q2 q7 _ _ (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) a _ (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q51) q55
                                                                         (Tropic.Mag.twoMark q6 q2))) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) _ _
                                                                         (Tropic.spot_intro q6 q26 4 q21 23 rfl rfl) q52 q16 _ (Tropic.Mag.plus _ _ _ _ q73 _ q76) (@Tropic.checked q6 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q77 :) :);
                                                                         have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) q78 :); have q87 := (fun (q83 : Tropic.Cmp q6 q7 |a| a) =>
                                                                         have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q26 q2 _ (@Tropic.Mag.ofUnit q6 q26 q2 _ (@Tropic.Mag.ofOne q6 q26 _
                                                                         (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl))) _ (@Tropic.Mag.weak q6 q26 q2 q2 q12 _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) q8 _
                                                                         (@Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) (Classical.byContradiction q13) q16 (Tropic.Mag.rootMark q6 q2))) _ (@Tropic.Mag.plus q6 q26 q2 _
                                                                         (@Tropic.Mag.weak q6 q26 q2 q2 a _ (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) ha
                                                                         (@Tropic.Step.cmp_link q6 q7 _ a q83 q55) (Tropic.Mag.rootMark q6 q2)) _ q72) :); have q85 := (Tropic.Mag.plus _ _ _ _ q75 _ (@Tropic.Mag.plus q6 q26 q2 _
                                                                         (@Tropic.Mag.weak q6 q26 q2 q7 q8 _ (@Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) q10 _ (@Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) q4 q17 (Tropic.Mag.twoMark q6 q2)) _
                                                                         (@Tropic.Mag.weak q6 q26 q2 q7 _ _ (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) a _ (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) q83 q55 (Tropic.Mag.twoMark q6 q2))) :);
                                                                         have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 4 q21 23 rfl rfl) q52 q16 _
                                                                         (Tropic.Mag.plus _ _ _ _ q84 _ q85) (@Tropic.checked q6 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q86 :) :); have q88 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                         (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) q87 :); have q92 := (fun (q80 : ¬Tropic.Cmp q6 q7 |a| q22) => have q89 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                         (Tropic.spot_intro q6 q26 10 q22 23 rfl rfl) q80 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q88 (Tropic.Pack.spot
                                                                         (Nat.pow 23 10)) q89 :); (Tropic.Lin.finish q6 q26 false (|a|) false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q90) 0
                                                                         (@Tropic.checked q6 q26 _ 23 rfl rfl) q55 :) :); have q93 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q92) q55 :);
                                                                         have q94 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q6 a q23 q93) :); have q95 := (Tropic.Lin.ofGood q6 q26 true (|a|) true q24 (Tropic.Pack.spot
                                                                         (Nat.pow 23 13)) (Tropic.spot_intro q6 q26 13 q24 23 rfl rfl) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q79 (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 13))) q95 :); have q98 := (fun (q45 : ¬Tropic.Good q6 true true |a|) => Tropic.Lin.finish q6 q26 true (|a|) true (Tropic.Pack.spot
                                                                         (Nat.pow 23 8)) (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))
                                                                         (Tropic.Lin.plus _ _ _ _ _ q50 _ q96) 0 (@Tropic.checked q6 q26 _ 23 rfl rfl) q45 :); have q102 := (Tropic.Step.prod_sign q6 (|a|) q9 q10 rfl true false
                                                                         (Classical.byContradiction q98) (Classical.byContradiction q101) :); have q103 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q44) q102 :);
                                                                         (Tropic.Step.cmp_link _ _ _ _ q4 q17 q103 :) :); have q170 := (fun (q119 : Tropic.Cmp q6 q7 q8 q25) => have q136 := (fun (q134 : Tropic.Good q6 true true q25) =>
                                                                         have q135 := (Tropic.Step.sign_zero _ q25 (@Tropic.Op.maxY q6 q3 _) q134 :); (Tropic.Step.cmp_link _ _ _ _ q119 q17 q135 :) :); have q138 := (fun
                                                                         (q125 : ¬Tropic.Promo q6 true q25 q10) => have q126 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) q125 :);
                                                                         have q127 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q126 2 :); have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                         (Nat.pow 23 16)) q130 _ (Tropic.Lin.plus _ _ _ _ _ q127 _ q129) :); (Tropic.Lin.finish q6 q26 true q25 true (Tropic.Pack.spot (Nat.pow 23 18))
                                                                         (Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 23 17))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 17)))) 2))) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.plus (Tropic.Pack.times
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2))))
                                                                         (Tropic.Lin.plus _ _ _ _ _ q133 _ q131) 0 (@Tropic.checked q6 q26 _ 23 rfl rfl) q136 :) :); have q139 := (Tropic.Step.promo_cmp _ _ _ _
                                                                         (Classical.byContradiction q138) :); have q141 := (fun (q124 : Tropic.Good q6 false false |a|) => Tropic.Step.cmp_link _ q7 _ _ q139
                                                                         (Tropic.Step.cmp_link _ _ _ _ q119 q17) (Tropic.Step.prod_left q6 (|a|) q9 q10 rfl q124) :); have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q26 q2 _
                                                                         (@Tropic.Mag.ofMul q6 q26 _ _ (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q26 7 q9 23 rfl rfl) q10 _
                                                                         (Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q7 q25 q10 q139 (Tropic.Step.cmp_link _ _ _ _ q119 q17)))) _ q74 :); have q148 := (fun
                                                                         (q123 : Tropic.Promo q6 true |a| a) => have q142 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.promo_cmp _ _ _ _ q123) q141 :);
                                                                         have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) ha q142
                                                                         (Tropic.Mag.rootMark q6 q2) :); have q144 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q26 q2 _ (@Tropic.Mag.ofUnit q6 q26 q2 _ (@Tropic.Mag.ofOne q6 q26 _
                                                                         (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl))) _ (@Tropic.Mag.weak q6 q26 q2 q2 q12 _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) q8 _
                                                                         (Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) (Classical.byContradiction q13) q16 (Tropic.Mag.rootMark q6 q2))) _ (Tropic.Mag.plus _ _ _ _ q143 _ q72) :);
                                                                         have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q6 q26 q2 _ (@Tropic.Mag.weak q6 q26 q2 q7 q8 _ (Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) q25 _
                                                                         (Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) q119 q17 (Tropic.Mag.twoMark q6 q2)) _ (@Tropic.Mag.plus q6 q26 q2 _ (@Tropic.Mag.weak q6 q26 q2 q7 q25 _
                                                                         (Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) q139 (Tropic.Step.cmp_link _ _ _ _ q119 q17)
                                                                         (Tropic.Mag.twoMark q6 q2)) _ (@Tropic.Mag.weak q6 q26 q2 q7 _ _ (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) a _ (Tropic.spot_intro q6 q26 5 a 23 rfl rfl)
                                                                         (Tropic.Step.promo_cmp _ _ _ _ q123) q141 (Tropic.Mag.twoMark q6 q2)))) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 4 q21 23 rfl rfl) q52 q16 _ (Tropic.Mag.plus _ _ _ _ q144 _ q146)
                                                                         (@Tropic.checked q6 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                         (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) q148 :); have q156 := (fun (q153 : Tropic.Good q6 true true |a|) => have q154 := (Tropic.Step.prod_sign q6
                                                                         (|a|) q9 q10 rfl true false q153 (Classical.byContradiction q101) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q138) q154 :) :); have q158 := (fun
                                                                         (q122 : ¬Tropic.Cmp q6 q7 |a| q22) => have q150 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 10 q22 23 rfl rfl) q122 :);
                                                                         have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q150 :);
                                                                         have q152 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q26 _ _ _ q81) _ q151 :); (Tropic.Lin.finish q6 q26 true (|a|) true (Tropic.Pack.spot (Nat.pow 23 8))
                                                                         (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
                                                                         (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 10))))) q152 0 (@Tropic.checked q6 q26 _ 23 rfl rfl) q156 :) :); have q159 := (Tropic.Step.cmp_link _ _ _ _
                                                                         (Classical.byContradiction q158) q141 :); have q160 := (Tropic.Step.of_zero _ q24 true (Tropic.Op.maxComp q6 a q23 q159) :);
                                                                         have q161 := (Tropic.Lin.ofGood q6 q26 true (|a|) true q24 (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q6 q26 13 q24 23 rfl rfl) q160 :); have q164 := (fun
                                                                         (q120 : ¬Tropic.Promo q6 false |a| a) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) q120 :);
                                                                         have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q161 :);
                                                                         (Tropic.Lin.finish q6 q26 true (|a|) true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q162) 0 (@Tropic.checked q6 q26 _ 23 rfl rfl) q156 :) :);
                                                                         have q165 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q164) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                         (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) _ _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) ha (Tropic.Step.cmp_link _ q7 _ _ q165 q141) (Tropic.Mag.rootMark q6 q2) :);
                                                                         have q167 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q26 q2 _ (@Tropic.Mag.ofUnit q6 q26 q2 _ (@Tropic.Mag.ofOne q6 q26 _
                                                                         (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl))) _ (@Tropic.Mag.weak q6 q26 q2 q2 q12 _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) q8 _
                                                                         (Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) (Classical.byContradiction q13) q16 (Tropic.Mag.rootMark q6 q2))) _ (Tropic.Mag.plus _ _ _ _ q166 _ q72) :);
                                                                         have q168 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q6 q26 q2 _ (@Tropic.Mag.weak q6 q26 q2 q7 q8 _ (Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) q25 _
                                                                         (Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) q119 q17 (Tropic.Mag.twoMark q6 q2)) _ (@Tropic.Mag.plus q6 q26 q2 _ (@Tropic.Mag.weak q6 q26 q2 q7 q25 _
                                                                         (Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) q139 (Tropic.Step.cmp_link _ _ _ _ q119 q17)
                                                                         (Tropic.Mag.twoMark q6 q2)) _ (@Tropic.Mag.weak q6 q26 q2 q7 _ _ (Tropic.spot_intro q6 q26 8 (|a|) 23 rfl rfl) a _ (Tropic.spot_intro q6 q26 5 a 23 rfl rfl) q165 q141
                                                                         (Tropic.Mag.twoMark q6 q2)))) :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q26 3 q12 23 rfl rfl) _ _
                                                                         (Tropic.spot_intro q6 q26 4 q21 23 rfl rfl) q52 q16 _ (Tropic.Mag.plus _ _ _ _ q167 _ q168) (@Tropic.checked q6 q26 _ 23 rfl rfl) :);
                                                                         (Tropic.Mag.finish _ _ q169 :) :); have q171 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q26 18 q25 23 rfl rfl) q170 :);
                                                                         have q172 := (Tropic.Lin.plus _ _ _ _ _ q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q171 :); have q173 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                         (Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) q104 :); have q177 := (fun (q115 : ¬Tropic.Cmp q6 q7 q8 q20) => have q174 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                         (Tropic.spot_intro q6 q26 2 q20 23 rfl rfl) q115 :); have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q173 (Tropic.Pack.spot
                                                                         (Nat.pow 23 2)) q174 :); (Tropic.Lin.finish q6 q26 false q8 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot
                                                                         (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14))
                                                                         (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 23 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Lin.plus _ _ _ _ _ q172 _ q175) 0
                                                                         (@Tropic.checked q6 q26 _ 23 rfl rfl) q17 :) :); have q179 := (fun (q114 : Tropic.Good q6 true false q20) => Tropic.Step.cmp_link _ _ _ _
                                                                         (Classical.byContradiction q177) q17 (Tropic.Step.sign_zero _ _ q114 q37) :); have q181 := (fun (q105 : ¬Tropic.Cmp q6 q7 q20 q10) =>
                                                                         have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q26 0 q10 23 rfl rfl) q105 :); have q108 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 0))) q107 2 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 18)) q106 _ q108 :);
                                                                         have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 16)) q110 _ q109 :); (Tropic.Lin.finish q6 q26 true q20 false (Tropic.Pack.spot (Nat.pow 23 2))
                                                                         (Tropic.spot_intro q6 q26 2 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 23 17))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 23 17)))) 2))) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 23 18)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q111) 1
                                                                         (@Tropic.checked q6 q26 _ 23 rfl rfl) q179 :) :); have q182 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q177) q17 :);
                                                                         have q183 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q181) q182 :); have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                         (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q104 q183 _ (@Tropic.Mag.plus q6 q26 q7 _ (@Tropic.Mag.weak q6 q26 q7 q7 q8 _
                                                                         (Tropic.spot_intro q6 q26 1 q8 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q26 2 q20 23 rfl rfl) (Classical.byContradiction q177) q17 (@Tropic.Mag.rootMark q6 q7)) _
                                                                         (@Tropic.Mag.weak q6 q26 q7 q7 q20 _ (Tropic.spot_intro q6 q26 2 q20 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q26 0 q10 23 rfl rfl)
                                                                         (Classical.byContradiction q181) q182 (@Tropic.Mag.rootMark q6 q7))) (@Tropic.checked q6 q26 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q184 :)
                                                                       exact Classical.byContradiction q185)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := ieval (reader (step c v a)) w
   let q3 := ieval (a • Stage.rateRead c) w
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := q2 - q3
   have q8 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q7) fun h => Tropic.Step.zero q6) }) 0 (q2 - q3 - 0) 7 rfl rfl
   have q9 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q7) fun h => Tropic.Step.zero q6) }) 3
     (Tropic.Step.zero q6) 7 rfl rfl
   have q10 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q7) fun h => Tropic.Step.zero q6) }) 2 q7 7 rfl rfl
   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (Tropic.Op.subRow q6 q7 (Tropic.Step.zero q6))
   have q22 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q7) fun h => Tropic.Step.zero q6) }) 1
     (Tropic.Step.one q6) 7 rfl rfl
   have q23 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) (q2 - q3 - 0)) (@Iff.refl _) this
   have q24 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q7) fun h => Tropic.Step.zero q6) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q26 := fun (q1 : ¬AlmostEq (Scale.v z.G) q2 q3) => have q15 := (fun (q14 : ¬Tropic.Cmp q6 (Scale.v z.G) (Tropic.Step.one q6) q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q16 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q15) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) this)) :); have q18 := (fun (q4 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q7 (q2 - q3 - 0)) => have q12 := (Tropic.Lin.plus q6
     ({ base := 7, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q2 - q3 - 0) fun h => Tropic.Step.one q6) (Tropic.fork q6 2 (fun h => q7) fun h => Tropic.Step.zero q6) }) false q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))
     (Tropic.Lin.ofGood _ _ false q7 true _ _ q9 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q8 q4) :); have q13 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q7 _ q11) _ q12 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 2 q7 7 rfl rfl) _ q13 0 (@Tropic.checked q6 _ _ 7 rfl rfl) q16 :) :); have q19 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q18) q16 :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 _ 7 rfl rfl) _ _ q10 (Classical.byContradiction q15) (@Tropic.Step.cmp_z q6 _ _ _ (@Iff.mp _ _ (@Iff.refl _) this))
     (Tropic.Mag.rootMark q6 (Scale.v z.G)) :); have q21 := (Tropic.Mag.plus _ _ _ _ q20 _ (@Tropic.Mag.weak q6 _ _ _ q7 _ q10 _ _ q8 (Classical.byContradiction q18) q16 (@Tropic.Mag.twoMark q6 _)) :);
     have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q22 q23 q19 _ q21 q24 :); (Tropic.Mag.finish _ _ q25 :)
   exact Classical.byContradiction q26)

def Clamp (x : Reel c v) (a : ℝˢ) := Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape (delta% ρ.2) (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) × ℝ) (fun ρ => Block.Clamp (Tape.block (delta% (delta% ρ.1).2)) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx
  (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)))
  (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option
  (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) c) x) a)
def Clean (x : Reel c v) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K
    (delta% (delta% ρ.1).2))) (fun ρ => Qualified (admits (delta% (delta% (delta% (delta% ρ.1).1).1).2).book (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.2).t) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option
    (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) (tapes c v) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) c) x)

/-- Working size and qualified labels; starts moderate, test depths
bounded above by moderate. -/
structure Good (x : Reel c v) : Prop where
  sound : c.Sound
  clean : x.Clean
  clamp : ∃ a, z.G.Mod a ∧ x.Clamp a

variable {x y : Reel c v}

theorem Good.reads (h : x.Good) : Reads z ω x.reader (x.fare ω) := by
  obtain ⟨a,u,e⟩ := h.clamp
  refine reads_between (reads_step ω h.sound v u.neg) (reads_step ω h.sound v u)
    (bounded x) on_true ?_
  (suffices q0 : ∀ (F : Frame) {v : Option F.K.V} {c : Ctx (Catalog.Sym (Catalog.tokens F.C))} {x : Tape c (Clock.ports F.K v)} (a : ℝ), Block.Clamp (Tape.block x) a → ∀ (w : Oracle.World), True → (fun w => Db.fare (F.reader.table w) v
     (Tape.step c (-a))) w ≤ (fun w => Db.fare (F.reader.table w) v x) w ∧ (fun w => Db.fare (F.reader.table w) v x) w ≤ (fun w => Db.fare (F.reader.table w) v (Tape.step c a)) w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q10 := modes z
      let q16 := contexts z
      let q24 := tapes c v
      let q27 := fixed ℝ
      let q41 := step c v (-a)
      let q42 := reader q41
      have q75 := fun (q43 : ShelfModel.Stage) => have q73 := (fun (q44 : ShelfModel.Sample → Frame) (q45 : Rep q43 z.f q44) => have q71 := (fun (q46 : Reidx q43) (q47 : (i : ShelfModel.Sample) → Option (q44 (q46.run i)).K.V)
        (q48 : Rep q46.stage v q47) => have q69 := (fun (q49 : Reidx q46.stage) (q50 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q44 (q46.run (q49.run i))).C))) (q51 : Rep q49.stage c q50) =>
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q44 (q46.run (q49.run i))) (@Transfer.Prog.models_empty q49.stage) (Rep.reidx (Rep.reidx q45 q46) q49) :); have q53 := (Transfer.Prog.models_push _
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ q50 q52 q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q47 (q49.run i)) q53 (@Rep.reidx _ q10 _ v q47 q48 q49) :);
        have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q54 :); have q68 := (fun (q56 : Reidx q49.stage) (q57 : (i : ShelfModel.Sample) → Tape (q50 (q56.run i)) (Clock.ports (q44 (q46.run
        (q49.run (q56.run i)))).K (q47 (q49.run (q56.run i))))) (q58 : Rep q56.stage q41 q57) => have q59 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q46) q49) q56 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
        (fun i => q44 (q46.run (q49.run (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q50 (q56.run i)) q60
        (@Rep.reidx _ q16 _ c q50 q51 q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q47 (q49.run (q56.run i))) q61 (Rep.reidx (@Rep.reidx _ q10 _ v q47 q48 q49) q56) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q24 _ q41 _ q57 q62 q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i =>
        Oracle.World) (@Transfer.Prog.models_empty q56.stage) (@Transfer.tr_std q56.stage Type Oracle.World) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => ℝ) q64
        (@Transfer.tr_std q56.stage Type ℝ) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare
        (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q63 q66 :); (Transfer.doneBase q56.stage _ q67 :) :); (Transfer.discharge _ _ q24 _ _ q55 q68 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q43 q4 _ z.f q44 q45 q46))) q69 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q43 _ _ _ _
        (@Transfer.Prog.models_push q43 (PUnit.{1}) _ q4 _ z.f _ q44 (@Transfer.Prog.models_empty q43) q45)) q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 2) Frame) q73 :)
      have q107 := fun (q80 : ShelfModel.Stage) => have q105 := (fun (q81 : ShelfModel.Sample → Frame) (q82 : Rep q80 z.f q81) => have q103 := (fun (q83 : Reidx q80) (q84 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q81
        (q83.run i)).C))) (q85 : Rep q83.stage c q84) => have q101 := (fun (q86 : ShelfModel.Sample → ℝ) (q87 : Rep q83.stage (-a) q86) => have q99 := (fun (q88 : Reidx q83.stage) (q89 : (i : ShelfModel.Sample) → Option (q81 (q83.run
        (q88.run i))).K.V) (q90 : Rep q88.stage v q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q81 (q83.run (q88.run i))) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx
        (Rep.reidx q82 q83) q88) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q10 _ v _ q89 q91 q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 _ c _
        (fun i => q84 (q88.run i)) q92 (@Rep.reidx _ q16 _ c q84 q85 q88) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (-a) _ (fun i => q86 (q88.run i)) q93 (Rep.reidx q87 q88) :); have q95 := (Transfer.Prog.models_push _
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q84 (q88.run i)) q91 (@Rep.reidx _ q16 _ c q84 q85 q88) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ q89 q95 q90 :);
        have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q96 :); have q98 := (@Transfer.Prog.fits q88.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape.step ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q27 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Option ρ.2.K.V) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) c) (-a)) q24 (fun i => ⟨⟨⟨⟨PUnit.unit, q81 (q83.run (q88.run i))⟩, q89 i⟩, q84 (q88.run i)⟩, q86 (q88.run i)⟩) q94 q97 :);
        (Transfer.doneBase q88.stage _ q98 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q80 q4 _ z.f q81 q82 q83))) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83.stage Type ℝ) q101 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType q80 _ _ _ _
        (@Transfer.Prog.models_push q80 (PUnit.{1}) _ q4 _ z.f _ q81 (@Transfer.Prog.models_empty q80) q82)) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 (Type 2) Frame) q105 :)
      have q155 := fun (q122 : ShelfModel.Stage) => have q153 := (fun (q123 : ShelfModel.Sample → Frame) (q124 : Rep q122 z.f q123) => have q151 := (fun (q125 : Reidx q122) (q126 : (i : ShelfModel.Sample) → Option (q123 (q125.run i)).K.V)
        (q127 : Rep q125.stage v q126) => have q149 := (fun (q128 : Reidx q125.stage) (q129 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q123 (q125.run (q128.run i))).C))) (q130 : Rep q128.stage c q129) =>
        have q131 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q123 (q125.run (q128.run i))) (@Transfer.Prog.models_empty q128.stage) (Rep.reidx (Rep.reidx q124 q125) q128) :);
        have q132 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ q129 q131 q130 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q126
        (q128.run i)) q132 (@Rep.reidx _ q10 _ v q126 q127 q128) :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q133 :); have q148 := (fun (q135 : Reidx q128.stage)
        (q136 : (i : ShelfModel.Sample) → Tape (q129 (q135.run i)) (Clock.ports (q123 (q125.run (q128.run (q135.run i)))).K (q126 (q128.run (q135.run i))))) (q137 : Rep q135.stage x q136) => have q138 := (Rep.reidx (Rep.reidx
        (Rep.reidx q124 q125) q128) q135 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q123 (q125.run (q128.run (q135.run i)))) (@Transfer.Prog.models_empty q135.stage) q138 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q129 (q135.run i)) q139 (@Rep.reidx _ q16 _ c q129 q130 q135) :); have q141 := (Rep.reidx
        (@Rep.reidx _ q10 _ v q126 q127 q128) q135 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q126 (q128.run (q135.run i))) q140 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ =>
        Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q24 _ x _ q136 q142 q137 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q135.stage) (@Transfer.tr_std q135.stage Type Oracle.World) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => ℝ) q144
        (@Transfer.tr_std q135.stage Type ℝ) :); have q146 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q145 :); have q147 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare
        (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q143 q146 :); (Transfer.doneBase q135.stage _ q147 :) :); (Transfer.discharge _ _ q24 _ _ q134 q148 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q122 q4 _ z.f q123 q124 q125))) q149 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q122 _ _ _ _
        (@Transfer.Prog.models_push q122 (PUnit.{1}) _ q4 _ z.f _ q123 (@Transfer.Prog.models_empty q122) q124)) q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q122 (Type 2) Frame) q153 :)
      let q162 := step c v a
      have q197 := fun (q164 : ShelfModel.Stage) => have q195 := (fun (q165 : ShelfModel.Sample → Frame) (q166 : Rep q164 z.f q165) => have q193 := (fun (q167 : Reidx q164) (q168 : (i : ShelfModel.Sample) → Option (q165 (q167.run i)).K.V)
        (q169 : Rep q167.stage v q168) => have q191 := (fun (q170 : Reidx q167.stage) (q171 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q165 (q167.run (q170.run i))).C))) (q172 : Rep q170.stage c q171) =>
        have q173 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q165 (q167.run (q170.run i))) (@Transfer.Prog.models_empty q170.stage) (Rep.reidx (Rep.reidx q166 q167) q170) :);
        have q174 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ q171 q173 q172 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q168
        (q170.run i)) q174 (@Rep.reidx _ q10 _ v q168 q169 q170) :); have q176 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q175 :); have q190 := (fun (q177 : Reidx q170.stage)
        (q178 : (i : ShelfModel.Sample) → Tape (q171 (q177.run i)) (Clock.ports (q165 (q167.run (q170.run (q177.run i)))).K (q168 (q170.run (q177.run i))))) (q179 : Rep q177.stage q162 q178) => have q180 := (Rep.reidx (Rep.reidx
        (Rep.reidx q166 q167) q170) q177 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q165 (q167.run (q170.run (q177.run i)))) (@Transfer.Prog.models_empty q177.stage) q180 :);
        have q182 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q171 (q177.run i)) q181 (@Rep.reidx _ q16 _ c q171 q172 q177) :); have q183 := (Rep.reidx
        (@Rep.reidx _ q10 _ v q168 q169 q170) q177 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q168 (q170.run (q177.run i))) q182 q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ =>
        Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q24 _ q162 _ q178 q184 q179 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q177.stage) (@Transfer.tr_std q177.stage Type Oracle.World) :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => ℝ) q186
        (@Transfer.tr_std q177.stage Type ℝ) :); have q188 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q187 :); have q189 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare
        (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q185 q188 :); (Transfer.doneBase q177.stage _ q189 :) :); (Transfer.discharge _ _ q24 _ _ q176 q190 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q164 q4 _ z.f q165 q166 q167))) q191 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q164 _ _ _ _
        (@Transfer.Prog.models_push q164 (PUnit.{1}) _ q4 _ z.f _ q165 (@Transfer.Prog.models_empty q164) q166)) q193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q164 (Type 2) Frame) q195 :)
      have q225 := fun (q198 : ShelfModel.Stage) => have q223 := (fun (q199 : ShelfModel.Sample → Frame) (q200 : Rep q198 z.f q199) => have q221 := (fun (q201 : Reidx q198) (q202 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens
        (q199 (q201.run i)).C))) (q203 : Rep q201.stage c q202) => have q219 := (fun (q204 : ShelfModel.Sample → ℝ) (q205 : Rep q201.stage a q204) => have q217 := (fun (q206 : Reidx q201.stage) (q207 : (i : ShelfModel.Sample) → Option (q199
        (q201.run (q206.run i))).K.V) (q208 : Rep q206.stage v q207) => have q209 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q199 (q201.run (q206.run i))) (@Transfer.Prog.models_empty q206.stage) (Rep.reidx
        (Rep.reidx q200 q201) q206) :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q10 _ v _ q207 q209 q208 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q16 _ c _ (fun i => q202 (q206.run i)) q210 (@Rep.reidx _ q16 _ c q202 q203 q206) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ a _ (fun i => q204 (q206.run i)) q211
        (Rep.reidx q205 q206) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q202 (q206.run i)) q209 (@Rep.reidx _ q16 _ c q202 q203 q206) :);
        have q214 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ q207 q213 q208 :); have q215 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q214 :);
        have q216 := (@Transfer.Prog.fits q206.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ =>
        Tape.step ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) q27 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) c) a) q24 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q199 (q201.run (q206.run i))⟩, q207 i⟩, q202 (q206.run i)⟩, q204 (q206.run i)⟩) q212 q215 :); (Transfer.doneBase q206.stage _ q216 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q198 q4 _ z.f q199 q200 q201))) q217 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q201.stage Type ℝ) q219 :) :);
        (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType q198 _ _ _ _ (@Transfer.Prog.models_push q198 (PUnit.{1}) _ q4 _ z.f _ q199 (@Transfer.Prog.models_empty q198) q200)) q221 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q198 (Type 2) Frame) q223 :)
      have q251 := fun (q1 : ShelfModel.Stage) => have q249 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q247 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q245 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Option (q2 (q5.run (q7.run i))).K.V) (q9 : Rep q7.stage v q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q11 :); have q244 := (fun
        (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q13.run i)))).C))) (q15 : Rep q13.stage c q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
        (fun i => q2 (q5.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) q16 _ c _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q8 (q13.run i)) q18 (Rep.reidx q9 q13) :); have q20 := (Transfer.Prog.rep_readType _
        (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q19 :); have q243 := (fun (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → Tape (q14 (q21.run i)) (Clock.ports (q2 (q5.run (q7.run (q13.run (q21.run i))))).K (q8 (q13.run
        (q21.run i))))) (q23 : Rep q21.stage x q22) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q13) q21 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run
        (q13.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q10 _ v _ (fun i => q8 (q13.run (q21.run i))) q29 (Rep.reidx (Rep.reidx q9 q13) q21) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 _ c _ (fun i => q14 (q21.run i)) q30 (Rep.reidx q15 q21) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2
        (Clock.ports ρ.1.1.2.K ρ.1.2)) q24 _ x _ q22 q31 q23 :); have q241 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q21.stage a q25) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ a _ q25 q32 q26 :);
        have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q33 :); have q240 := (fun (q35 : Reidx q21.stage) (q36 : ∀ (i : ShelfModel.Sample), Block.Clamp (Tape.block (q22 (q35.run i))) (q25
        (q35.run i))) => have q235 := (fun (q37 : Obj.El Oracle.Worlds) (q38 : Reidx q35.stage) (q39 : ShelfModel.Sample → Oracle.World) (q40 : Rep q38.stage q37 q39) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
        (fun i => q2 (q5.run (q7.run (q13.run (q21.run (q35.run (q38.run i))))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q28 q35) q38) :); have q77 := (Rep.reidx (@Rep.reidx _ q16 _ c _
        (Rep.reidx q15 q21) q35) q38 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q14 (q21.run (q35.run (q38.run i)))) q76 q77 :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q8 (q13.run (q21.run (q35.run (q38.run i))))) q78 (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v _ (Rep.reidx
        (Rep.reidx q9 q13) q21) q35) q38) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q10 _ v _ (fun i => q8 (q13.run (q21.run (q35.run (q38.run i))))) q76 (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v _
        (Rep.reidx (Rep.reidx q9 q13) q21) q35) q38) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 _ c _ (fun i => q14 (q21.run (q35.run (q38.run i)))) q108 q77 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ a _ (fun i => q25 (q35.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q26 q35) q38) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instNegHy._proof_1 ℝ Real.instNeg a) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (-a) _ (fun i => -q25 (q35.run (q38.run i))) q109 q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q107) _ q112 :); have q114 := (@Transfer.Prog.models_push q38.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.2.K ρ.2)) q24 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) c) v) q41 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q21.run (q35.run (q38.run i))))))⟩, q14 (q21.run (q35.run
        (q38.run i)))⟩, q8 (q13.run (q21.run (q35.run (q38.run i))))⟩) (fun i => Tape.step (q14 (q21.run (q35.run (q38.run i)))) (-q25 (q35.run (q38.run i)))) q79 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q75) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q38.stage)
        (@Transfer.tr_std q38.stage Type Oracle.World) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => ℝ) q116 (@Transfer.tr_std q38.stage Type ℝ) :);
        have q118 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q27) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q27) q42 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q35.run
        (q38.run i))))))).reader.table w) (q8 (q13.run (q21.run (q35.run (q38.run i))))) (Tape.step (q14 (q21.run (q35.run (q38.run i)))) (-q25 (q35.run (q38.run i))))) q117 q115 :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q37 _ q39 q118 q40 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q27 q42 q37) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (ieval q42 q37) _
        (fun i => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q35.run (q38.run i))))))).reader.table (q39 i)) (q8 (q13.run (q21.run (q35.run (q38.run i))))) (Tape.step (q14 (q21.run (q35.run (q38.run i)))) (-q25 (q35.run (q38.run i)))))
        (@Transfer.Prog.models_empty q38.stage) q120 :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q155) _ (@Transfer.Prog.models_push _ _ _ q24 _ x _ _ q79 (@Rep.reidx _ q24 _ x _
        (@Rep.reidx _ q24 _ x q22 q23 q35) q38)) :); have q157 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q27) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q27) (reader x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2
        (q5.run (q7.run (q13.run (q21.run (q35.run (q38.run i))))))).reader.table w) (q8 (q13.run (q21.run (q35.run (q38.run i))))) (q22 (q35.run (q38.run i)))) q117 q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q37 _ q39 q157 q40 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q27 (reader x) q37) _ q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (ieval
        (reader x) q37) _ (fun i => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q35.run (q38.run i))))))).reader.table (q39 i)) (q8 (q13.run (q21.run (q35.run (q38.run i))))) (q22 (q35.run (q38.run i)))) q121 q159 :);
        have q161 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q160 :); have q163 := (@ieval._proof_1 Oracle.Worlds q27 (reader q162) q37 :); have q226 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q225) _
        (@Transfer.Prog.models_push _ _ _ q27 _ a _ _ q109 (Rep.reidx (Rep.reidx q26 q35) q38)) :); have q227 := (@Transfer.Prog.models_push q38.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q24 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q10
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) c) v) q162 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run
        (q13.run (q21.run (q35.run (q38.run i))))))⟩, q14 (q21.run (q35.run (q38.run i)))⟩, q8 (q13.run (q21.run (q35.run (q38.run i))))⟩) (fun i => Tape.step (q14 (q21.run (q35.run (q38.run i)))) (q25 (q35.run (q38.run i)))) q79 q226 :);
        have q228 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q197) _ q227 :); have q229 := (@Transfer.Prog.models_push q38.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q27)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q27) (reader q162) (fun i =>
        ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q35.run (q38.run i))))))).reader.table w) (q8 (q13.run (q21.run (q35.run (q38.run i))))) (Tape.step (q14 (q21.run (q35.run (q38.run i))))
        (q25 (q35.run (q38.run i))))) q117 q228 :); have q230 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q37 _ q39 q229 q40 :); have q231 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (ieval (reader x) q37) _
        (fun i => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q35.run (q38.run i))))))).reader.table (q39 i)) (q8 (q13.run (q21.run (q35.run (q38.run i))))) (q22 (q35.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q159 :);
        have q232 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (ieval (reader q162) q37) _ (fun i => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q35.run (q38.run i))))))).reader.table (q39 i)) (q8 (q13.run (q21.run (q35.run
        (q38.run i))))) (Tape.step (q14 (q21.run (q35.run (q38.run i)))) (q25 (q35.run (q38.run i))))) q231 (Transfer.Prog.rep_read _ _ _ _ _ q163 _ q230) :); have q233 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q232 :);
        (Transfer.tr_arrow _ _ _ _ (@Transfer.tr_const q38.stage True) (Transfer.tr_and _ _ _ _ q161 q233) :) :); have q236 := (Transfer.tr_all _ _ (fun w => True → ieval q42 w ≤ ieval (reader x) w ∧ ieval (reader x) w ≤ ieval
        (reader q162) w) (fun i w => True → Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q35.run i)))))).reader.table w) (q8 (q13.run (q21.run (q35.run i)))) (Tape.step (q14 (q21.run (q35.run i))) (-q25 (q35.run i))) ≤ Db.fare ((q2
        (q5.run (q7.run (q13.run (q21.run (q35.run i)))))).reader.table w) (q8 (q13.run (q21.run (q35.run i)))) (q22 (q35.run i)) ∧ Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q35.run i)))))).reader.table w) (q8 (q13.run (q21.run
        (q35.run i)))) (q22 (q35.run i)) ≤ Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q35.run i)))))).reader.table w) (q8 (q13.run (q21.run (q35.run i)))) (Tape.step (q14 (q21.run (q35.run i))) (q25 (q35.run i))))
        (@Transfer.tr_std q35.stage Type Oracle.World) q235 :); have q238 := (fun (q237 : ShelfModel.Sample) => q0 _ _ (q36 q237) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q236 q238) :) :);
        (Transfer.dischargeProof _ _ _ e _ q34 q240 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℝ) q241 :) :); (Transfer.discharge _ _ q24 _ _ q20 q243 :) :); (Transfer.discharge _ _ q16 _ _ q12 q244 :) :);
        (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q245 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q247 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q249 :)
      exact Transfer.doneClose _ _ q251); clear c v x reads h a u e; intro F v c x a e)
  exact fun w _ => ⟨(F.reader.blanket w).fare_mono (Tape.clamp_lower e),
    (F.reader.blanket w).fare_mono (Tape.clamp_upper e)⟩

set_option maxHeartbeats 4000000 in
theorem Good.mono (h : x.Good) (k : y.Good) (le : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape (delta% ρ.2)
  (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) × Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Tape.scene
  (delta% (delta% ρ.1).2) ≤ Tape.scene (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape (delta% ρ.2) (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) (fun ρ => Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2))) (tapes c v) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)))
  (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option
  (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) c) x) y))) :
    x.fare ω ≤ y.fare ω := by
  refine (h.reads ω).le (k.reads ω) on_true ?_
  (suffices q0 : ∀ (F : Frame) {v : Option F.K.V} {c : Ctx (Catalog.Sym (Catalog.tokens F.C))} {x y : Tape c (Clock.ports F.K v)}, Tape.scene x ≤ Tape.scene y → ∀ (w : Oracle.World), True → (fun w => Db.fare
     (F.reader.table w) v x) w ≤ (fun w => Db.fare (F.reader.table w) v y) w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q9 := modes z
      let q15 := contexts z
      let q23 := tapes c v
      have q77 := fun (q45 : ShelfModel.Stage) => have q75 := (fun (q46 : ShelfModel.Sample → Frame) (q47 : Rep q45 z.f q46) => have q73 := (fun (q48 : Reidx q45) (q49 : (i : ShelfModel.Sample) → Option (q46 (q48.run i)).K.V)
        (q50 : Rep q48.stage v q49) => have q71 := (fun (q51 : Reidx q48.stage) (q52 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q46 (q48.run (q51.run i))).C))) (q53 : Rep q51.stage c q52) =>
        have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q46 (q48.run (q51.run i))) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx (Rep.reidx q47 q48) q51) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q15 _ c _ q52 q54 q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q9 _ v _ (fun i => q49 (q51.run i)) q55
        (@Rep.reidx _ q9 _ v q49 q50 q51) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q56 :); have q70 := (fun (q58 : Reidx q51.stage) (q59 : (i : ShelfModel.Sample) → Tape (q52
        (q58.run i)) (Clock.ports (q46 (q48.run (q51.run (q58.run i)))).K (q49 (q51.run (q58.run i))))) (q60 : Rep q58.stage x q59) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx q47 q48) q51) q58 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q46 (q48.run (q51.run (q58.run i)))) (@Transfer.Prog.models_empty q58.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.2.C))) q15 _ c _ (fun i => q52 (q58.run i)) q62 (@Rep.reidx _ q15 _ c q52 q53 q58) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q9 _ v _ (fun i => q49 (q51.run
        (q58.run i))) q63 (Rep.reidx (@Rep.reidx _ q9 _ v q49 q50 q51) q58) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q23 _ x _ q59 q64 q60 :); have q66 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q58.stage) (@Transfer.tr_std q58.stage Type Oracle.World) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q66 (@Transfer.tr_std q58.stage Type ℝ) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q69 := (Transfer.Prog.fits _ (fun ρ =>
        Oracle.World → ℝ) (fun ρ w => Db.fare (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q65 q68 :); (Transfer.doneBase q58.stage _ q69 :) :); (Transfer.discharge _ _ q23 _ _ q57 q70 :) :); (Transfer.discharge _ _ q15 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q45 _ _ z.f q46 q47 q48))) q71 :) :); (Transfer.discharge _ _ q9 _ _
        (@Transfer.Prog.rep_readType q45 _ _ _ _ (@Transfer.Prog.models_push q45 (PUnit.{1}) _ _ _ z.f _ q46 (@Transfer.Prog.models_empty q45) q47)) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 2) Frame) q75 :)
      have q121 := fun (q89 : ShelfModel.Stage) => have q119 := (fun (q90 : ShelfModel.Sample → Frame) (q91 : Rep q89 z.f q90) => have q117 := (fun (q92 : Reidx q89) (q93 : (i : ShelfModel.Sample) → Option (q90 (q92.run i)).K.V)
        (q94 : Rep q92.stage v q93) => have q115 := (fun (q95 : Reidx q92.stage) (q96 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q90 (q92.run (q95.run i))).C))) (q97 : Rep q95.stage c q96) =>
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q90 (q92.run (q95.run i))) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx q91 q92) q95) :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q15 _ c _ q96 q98 q97 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q9 _ v _ (fun i => q93 (q95.run i)) q99
        (@Rep.reidx _ q9 _ v q93 q94 q95) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q100 :); have q114 := (fun (q102 : Reidx q95.stage) (q103 : (i : ShelfModel.Sample) → Tape (q96
        (q102.run i)) (Clock.ports (q90 (q92.run (q95.run (q102.run i)))).K (q93 (q95.run (q102.run i))))) (q104 : Rep q102.stage y q103) => have q105 := (Rep.reidx (Rep.reidx (Rep.reidx q91 q92) q95) q102 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q90 (q92.run (q95.run (q102.run i)))) (@Transfer.Prog.models_empty q102.stage) q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
        Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q15 _ c _ (fun i => q96 (q102.run i)) q106 (@Rep.reidx _ q15 _ c q96 q97 q102) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q9 _ v _ (fun i => q93 (q95.run
        (q102.run i))) q107 (Rep.reidx (@Rep.reidx _ q9 _ v q93 q94 q95) q102) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q23 _ y _ q103 q108 q104 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q102.stage) (@Transfer.tr_std q102.stage Type Oracle.World) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q110 (@Transfer.tr_std q102.stage Type ℝ) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.fits _ (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) _ Oracle.Read _ q109 q112 :); (Transfer.doneBase q102.stage _ q113 :) :);
        (Transfer.discharge _ _ q23 _ _ q101 q114 :) :); (Transfer.discharge _ _ q15 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q89 _ _ z.f q90 q91 q92))) q115 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType q89 _ _ _ _ (@Transfer.Prog.models_push q89 (PUnit.{1}) _ _ _ z.f _ q90
        (@Transfer.Prog.models_empty q89) q91)) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q89 (Type 2) Frame) q119 :)
      have q143 := fun (q1 : ShelfModel.Stage) => have q141 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q139 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q137 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q6.run i))).K.V) (q8 : Rep q6.stage v q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
        (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q10 :); have q136 := (fun
        (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q12.run i)))).C))) (q14 : Rep q12.stage c q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) q15 _ c _ q13 q16 q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q9 _ v _ (fun i => q7 (q12.run i)) q17 (Rep.reidx q8 q12) :); have q19 := (Transfer.Prog.rep_readType _
        (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q18 :); have q135 := (fun (q20 : Reidx q12.stage) (q21 : (i : ShelfModel.Sample) → Tape (q13 (q20.run i)) (Clock.ports (q2 (q4.run (q6.run (q12.run (q20.run i))))).K (q7 (q12.run
        (q20.run i))))) (q22 : Rep q20.stage x q21) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run (q12.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q15 _ c _ (fun i => q13 (q20.run i)) q25
        (Rep.reidx q14 q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q9 _ v _ (fun i => q7 (q12.run (q20.run i))) q26 (Rep.reidx (Rep.reidx q8 q12) q20) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q27 :); have q134 := (fun (q29 : Reidx q20.stage) (q30 : (i : ShelfModel.Sample) → Tape (q13 (q20.run (q29.run i))) (Clock.ports (q2 (q4.run (q6.run (q12.run (q20.run (q29.run i)))))).K
        (q7 (q12.run (q20.run (q29.run i)))))) (q31 : Rep q29.stage y q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q20.run (q29.run i))))))
        (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ z.f _ q24 q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q9 _ v _ (fun i => q7 (q12.run (q20.run (q29.run i)))) q32 (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q12) q20) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q15 _ c _ (fun i => q13 (q20.run (q29.run i))) q33 (Rep.reidx (Rep.reidx q14 q20) q29) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) q23 _ x _ (fun i => q21 (q29.run i)) q34 (@Rep.reidx _ q23 _ x q21 q22 q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) q23 _ y _ q30 q35 q31 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Tape.scene ρ.1.2 ≤ Tape.scene ρ.2) _ _ q36 :); have q133 := (fun (q38 : Reidx q29.stage)
        (q39 : ∀ (i : ShelfModel.Sample), Tape.scene (q21 (q29.run (q38.run i))) ≤ Tape.scene (q30 (q38.run i))) => have q128 := (fun (q40 : Obj.El Oracle.Worlds) (q41 : Reidx q38.stage) (q42 : ShelfModel.Sample → Oracle.World)
        (q43 : Rep q41.stage q40 q42) => have q44 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (reader x) q40 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q20.run
        (q29.run (q38.run (q41.run i)))))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q24 q29) q38) q41) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.2.C))) q15 _ c _ (fun i => q13 (q20.run (q29.run (q38.run (q41.run i))))) q78 (@Rep.reidx _ q15 _ c _ (@Rep.reidx _ q15 _ c _ (Rep.reidx (Rep.reidx q14 q20) q29) q38) q41) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q9 _ v _ (fun i => q7 (q12.run (q20.run (q29.run (q38.run (q41.run i)))))) q79 (@Rep.reidx _ q9 _ v _ (@Rep.reidx _ q9 _ v _ (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q12) q20) q29) q38) q41) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) q23 _ x _ (fun i => q21 (q29.run (q38.run (q41.run i)))) q80 (@Rep.reidx _ q23 _ x _
        (@Rep.reidx _ q23 _ x _ (@Rep.reidx _ q23 _ x q21 q22 q29) q38) q41) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q41.stage) (@Transfer.tr_std q41.stage Type Oracle.World) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q83 (@Transfer.tr_std q41.stage Type ℝ) :); have q85 := (@Transfer.Prog.models_push q41.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (reader x)
        (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q12.run (q20.run (q29.run (q38.run (q41.run i)))))))).reader.table w) (q7 (q12.run (q20.run (q29.run (q38.run (q41.run i)))))) (q21 (q29.run
        (q38.run (q41.run i))))) q84 q82 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q40 _ q42 q85 q43 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval (reader x) q40) _
        (fun i => Db.fare ((q2 (q4.run (q6.run (q12.run (q20.run (q29.run (q38.run (q41.run i)))))))).reader.table (q42 i)) (q7 (q12.run (q20.run (q29.run (q38.run (q41.run i)))))) (q21 (q29.run (q38.run (q41.run i)))))
        (@Transfer.Prog.models_empty q41.stage) (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q86) :); have q88 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (reader y) q40 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q121) _ (@Transfer.Prog.models_push _ _ _ q23 _ y _ _ q80 (@Rep.reidx _ q23 _ y _ (@Rep.reidx _ q23 _ y q30 q31 q38) q41)) :); have q123 := (@Transfer.Prog.models_push q41.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (reader y) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q12.run (q20.run (q29.run (q38.run
        (q41.run i)))))))).reader.table w) (q7 (q12.run (q20.run (q29.run (q38.run (q41.run i)))))) (q30 (q38.run (q41.run i)))) q84 q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q40 _ q42 q123 q43 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval (reader y) q40) _ (fun i => Db.fare ((q2 (q4.run (q6.run (q12.run (q20.run (q29.run (q38.run
        (q41.run i)))))))).reader.table (q42 i)) (q7 (q12.run (q20.run (q29.run (q38.run (q41.run i)))))) (q30 (q38.run (q41.run i)))) q87 (Transfer.Prog.rep_read _ _ _ _ _ q88 _ q124) :); have q126 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q125 :); (Transfer.tr_arrow _ _ _ _ (@Transfer.tr_const q41.stage True) q126 :) :); have q129 := (Transfer.tr_all _ _ (fun w => True → ieval (reader x) w ≤ ieval (reader y) w) (fun i w => True → Db.fare ((q2 (q4.run
        (q6.run (q12.run (q20.run (q29.run (q38.run i))))))).reader.table w) (q7 (q12.run (q20.run (q29.run (q38.run i))))) (q21 (q29.run (q38.run i))) ≤ Db.fare ((q2 (q4.run (q6.run (q12.run (q20.run (q29.run
        (q38.run i))))))).reader.table w) (q7 (q12.run (q20.run (q29.run (q38.run i))))) (q30 (q38.run i))) (@Transfer.tr_std q38.stage Type Oracle.World) q128 :); have q131 := (fun (q130 : ShelfModel.Sample) => q0 _ (q39 q130) :);
        (Transfer.doneBase q38.stage _ (Transfer.finish _ _ q129 q131) :) :); (Transfer.dischargeProof _ _ _ le _ q37 q133 :) :); (Transfer.discharge _ _ q23 _ _ q28 q134 :) :); (Transfer.discharge _ _ q23 _ _ q19 q135 :) :);
        (Transfer.discharge _ _ q15 _ _ q11 q136 :) :); (Transfer.discharge _ _ q9 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q137 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q141 :)
      exact Transfer.doneClose _ _ q143); clear c v x y mono h k le; intro F v c x y le); exact fun w _ => (F.reader.blanket w).fare_mono le

theorem good_step (h : c.Sound) (v) {a} (ha : z.G.Mod a) : (step c v a).Good := by
  refine ⟨h, ?_, |a|,by (set_option backward.isDefEq.respectTransparency false in
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         let q5 := Tropic.Step.two q4
                         let q7 := Tropic.Step.one q4
                         have q9 := fun (q6 : Tropic.Good q4 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q6)
                         let q11 := Tropic.Op.neg q4 a
                         let q12 := Tropic.Op.sub q4 |a| q11
                         let q13 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => a) (Tropic.fork q4 1 (fun h => |a|) fun h => q12)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q7) fun h => q11)
                           (Tropic.fork q4 5 (fun h => Tropic.Step.zero q4) fun h => Tropic.Op.sub q4 |a| a)) }
                         have q16 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                         have q20 := Tropic.spot_intro q4 q13 5 (Tropic.Step.zero q4) 15 rfl rfl
                         have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 a 15 rfl rfl) _ _ q20 (Tropic.Op.negRow q4 a)
                         have q22 := Tropic.spot_intro q4 q13 6 (Tropic.Op.sub q4 |a| a) 15 rfl rfl
                         have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro q4 q13 0 a 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 (|a|) 15 rfl rfl) (Tropic.Op.subRow q4 (|a|) a)
                         have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q12 _ (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) _ _
                           (Tropic.spot_intro q4 q13 1 (|a|) 15 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                         have q25 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24)
                         have q26 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                         have q27 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q20 (Tropic.Step.of_zero _ _ false q26)
                         have q28 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.spot (Nat.pow 15 5)) q27
                         have q33 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q4 q13 _ (@Tropic.Lin.radd q4 q13 q12 _ (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) q11 _ (Tropic.spot_intro q4 q13 4 q11 15 rfl rfl) _ _
                           (Tropic.spot_intro q4 q13 1 (|a|) 15 rfl rfl) (@Tropic.Op.subRow q4 _ q11)))
                         have q34 := Tropic.Lin.ofZero q4 q13 false (|a|) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) q33
                         have q35 := Tropic.Lin.ofGood q4 q13 false (|a|) false (Tropic.Step.zero q4) (Tropic.Pack.spot (Nat.pow 15 5)) q20 q26
                         have q36 := Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.spot (Nat.pow 15 5)) q35
                         have q56 := Tropic.checked q4 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                         have q58 := fun (q1 : ¬Scale.Mod z.G |a|) => have q18 := (fun (q2 : Tropic.Cmp q4 q5 |a| a) => have q10 := (Tropic.Step.cmp_link _ _ _ _ q2 (Tropic.Step.cmp_z q4 (Scale.v z.G) (|a|) q7 q1) :);
                           have q14 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 a 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 3 q7 15 rfl rfl) ha q10 (Tropic.Mag.rootMark q4 (Scale.v z.G)) :);
                           have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 (|a|) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 a 15 rfl rfl) q2 (Tropic.Step.cmp_z q4 (Scale.v z.G) (|a|) q7 q1) (Tropic.Mag.twoMark q4
                           (Scale.v z.G)) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q13 3 q7 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 (|a|) 15 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q14 _ q15) q16 :);
                           (Tropic.Mag.finish _ _ q17 :) :); have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q13 0 a 15 rfl rfl) q18 :); have q41 := (fun (q32 : ¬Tropic.Cmp q4 q5 |a| q12) =>
                           have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) q32 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q37
                           (Tropic.Pack.spot (Nat.pow 15 2)) q38 :); (Tropic.Lin.finish q4 q13 false (|a|) false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q13 1 (|a|) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v z.G) (|a|) q7 q1) :) :);
                           have q43 := (fun (q31 : ¬Tropic.Good q4 false false (Tropic.Op.sub q4 |a| a)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z q4 (Scale.v z.G) (|a|) q7 q1)
                           (Tropic.Op.maxComp q4 a q11 q31) :); have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q49 := (fun (q46 : Tropic.Good q4 true true q12) => have q47 := (Tropic.Step.sign_zero _ q12
                           (Tropic.Op.maxY q4 a q11) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_z q4 (Scale.v z.G) (|a|) q7 q1) q47 :) :); have q51 := (fun (q19 : ¬Tropic.Promo q4 true q12 a) =>
                           have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q13 0 a 15 rfl rfl) q19 :); have q30 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q29 2 :);
                           have q45 := (Tropic.Lin.plus _ _ _ _ _ q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q22 q44) :); (Tropic.Lin.finish q4 q13 true q12 true (Tropic.Pack.spot
                           (Nat.pow 15 2)) (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot
                           (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 15 1))))))) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))
                           (Tropic.Lin.plus _ _ _ _ _ q28 _ q45) 0 (@Tropic.checked q4 q13 _ 15 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :); have q53 := (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q41) (Tropic.Step.cmp_z q4 (Scale.v z.G) (|a|) q7 q1) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q13 1 (|a|) 15 rfl rfl) _ _
                           (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_z q4 (Scale.v z.G) (|a|) q7 q1) (Tropic.Mag.rootMark q4 q5) :); have q55 := (Tropic.Mag.weak _ _ _ q5 _ _
                           (Tropic.spot_intro q4 q13 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 0 a 15 rfl rfl) q52 q53 (Tropic.Mag.rootMark q4 q5) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q4 q13 0 a 15 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 (|a|) 15 rfl rfl) q18 (Tropic.Step.cmp_link _ q5 _ _ q52 q53) _ (Tropic.Mag.plus _ _ _ _ q54 _ q55) q56 :); (Tropic.Mag.finish _ _ q57 :)
                         exact Classical.byContradiction q58), ?_⟩
  · (suffices q0 : ∀ (capture : Frame) (v : Option capture.K.V) {c : Ctx (Catalog.Sym (Catalog.tokens capture.C))} {a : ℝ}, Qualified (admits capture.book v) (Tape.step c a).t from (by
        set_option backward.isDefEq.respectTransparency false in
        have q42 := fun (q15 : ShelfModel.Stage) => have q40 := (fun (q16 : ShelfModel.Sample → Frame) (q17 : Rep q15 z.f q16) => have q38 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q16
          (q18.run i)).C))) (q20 : Rep q18.stage c q19) => have q36 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q18.stage a q21) => have q34 := (fun (q23 : Reidx q18.stage) (q24 : (i : ShelfModel.Sample) → Option (q16 (q18.run
          (q23.run i))).K.V) (q25 : Rep q23.stage v q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q16 (q18.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
          (Rep.reidx q17 q18) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q24 q26 q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
          (contexts z) _ c _ (fun i => q19 (q23.run i)) q27 (@Rep.reidx _ _ _ c q19 q20 q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q21 (q23.run i)) q28 (Rep.reidx q22 q23) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q19 (q23.run i)) q26 (@Rep.reidx _ _ _ c q19 q20 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.1.2.K.V) (modes z) _ v _ q24 q30 q25 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q31 :); have q33 := (@Transfer.Prog.fits q23.stage
          ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape.step ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) a) (tapes c v)
          (fun i => ⟨⟨⟨⟨PUnit.unit, q16 (q18.run (q23.run i))⟩, q24 i⟩, q19 (q23.run i)⟩, q21 (q23.run i)⟩) q29 q32 :); (Transfer.doneBase q23.stage _ q33 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q15 _ _ z.f q16 q17 q18))) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℝ) q36 :) :);
          (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ _ _ z.f _ q16 (@Transfer.Prog.models_empty q15) q17)) q38 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Frame) q40 :)
        have q58 := fun (q1 : ShelfModel.Stage) => have q56 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q54 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q52 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage c q8) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
          (modes z) _ v _ (fun i => q5 (q7.run i)) q12 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ q8 q13 q9 :); have q50 := (fun
          (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage a q10) => have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q10 q14 q11) :);
          have q44 := (@Transfer.Prog.models_push q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) (step c v a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) (fun i => Tape.step (q8 i) (q10 i)) q14 q43 :);
          have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2.t) _ _ q44 :); have q48 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q46))) (q5 (q7.run q46)) (q8 q46) (q10 q46) :);
          (Transfer.doneBase q7.stage _ (Transfer.finish (Clean (step c v a)) _ q45 q48) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q50 :) :); (Transfer.discharge _ _ (contexts z) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q52 :) :); (Transfer.discharge _ _ (modes z) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q56 :)
        exact Transfer.doneClose _ _ q58); clear c good_step h v a ha; intro capture v c a); intro x hx; exact (Test.notMem_zero hx).elim
  · (suffices q0 : ∀ (capture : Frame), ∀ (x8 : Option capture.K.V), ∀ {x9 : Ctx (Catalog.Sym (Catalog.tokens capture.C))}, ∀ {x10 : ℝ}, @Block.Clamp (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))
       (Clock.ports capture.K x8) (Tape.block (Tape.step x9 x10)) (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ x10) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q42 := fun (q15 : ShelfModel.Stage) => have q40 := (fun (q16 : ShelfModel.Sample → Frame) (q17 : Rep q15 z.f q16) => have q38 := (fun (q18 : Reidx q15) (q19 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q16
          (q18.run i)).C))) (q20 : Rep q18.stage c q19) => have q36 := (fun (q21 : ShelfModel.Sample → ℝ) (q22 : Rep q18.stage a q21) => have q34 := (fun (q23 : Reidx q18.stage) (q24 : (i : ShelfModel.Sample) → Option (q16 (q18.run
          (q23.run i))).K.V) (q25 : Rep q23.stage v q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q16 (q18.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
          (Rep.reidx q17 q18) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q24 q26 q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
          (contexts z) _ c _ (fun i => q19 (q23.run i)) q27 (@Rep.reidx _ _ _ c q19 q20 q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q21 (q23.run i)) q28 (Rep.reidx q22 q23) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q19 (q23.run i)) q26 (@Rep.reidx _ _ _ c q19 q20 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.1.2.K.V) (modes z) _ v _ q24 q30 q25 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q31 :); have q33 := (@Transfer.Prog.fits q23.stage
          ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape.step ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) a) (tapes c v)
          (fun i => ⟨⟨⟨⟨PUnit.unit, q16 (q18.run (q23.run i))⟩, q24 i⟩, q19 (q23.run i)⟩, q21 (q23.run i)⟩) q29 q32 :); (Transfer.doneBase q23.stage _ q33 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q15 _ _ z.f q16 q17 q18))) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℝ) q36 :) :);
          (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ _ _ z.f _ q16 (@Transfer.Prog.models_empty q15) q17)) q38 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Frame) q40 :)
        have q45 := @internal_abs ℝ Real.linearOrder Real.instAddGroup a
        have q53 := fun (q46 : ShelfModel.Stage) => have q51 := (fun (q47 : ShelfModel.Sample → ℝ) (q48 : Rep q46 a q47) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q47 (@Transfer.Prog.models_empty q46) q48 :);
          have q50 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q49 (@Transfer.tr_std q46 Type ℝ) :); (Transfer.doneBase q46 _ q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type ℝ) q51 :)
        have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q66 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q64 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage c q8) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
          (modes z) _ v _ (fun i => q5 (q7.run i)) q12 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ q8 q13 q9 :); have q62 := (fun
          (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage a q10) => have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q10 q14 q11) :);
          have q44 := (@Transfer.Prog.models_push q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) (step c v a) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) (fun i => Tape.step (q8 i) (q10 i)) q14 q43 :);
          have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q53) _ q54 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|a|) _ (fun i => |q10 i|) q44 (Transfer.rep_rewrite _ _ _ q45 _ _ q55) :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp
          (Tape.block ρ.1.2) ρ.2) _ _ q56 :); have q60 := (fun (q58 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q58))) (q5 (q7.run q58)) (q8 q58) (q10 q58) :); have q61 := (Transfer.finish (Clamp (step c v a) |a|) _ q57 q60 :);
          (Transfer.doneBase q7.stage _ q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q62 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q64 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q68 :)
        exact Transfer.doneClose _ _ q70); clear c good_step h v a ha; intro capture v c a); exact ⟨fun _ => le_rfl, fun _ hx => (Test.notMem_zero hx).elim⟩

/-- Price of a full step. `span` gives scenario estimate via scaling and stitching. -/
theorem fare_step (h : c.Sound) (v) {a} (ha : z.G.Mod a) :
    (step c v a).fare ω = z.G.res a * c.rate ω :=
  (reads_step ω h v ha).score_eq

theorem reads_zero (h : c.Sound) (v) : Reads z ω (step c v 0).reader 0 := by
  simpa using reads_step ω h v z.G.mod_zero

theorem Reads_fare {a : z.G.R} (r : Reads z ω x.reader a) : x.fare ω = a := r.score_eq
