-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Choreography
public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Retail
public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Baskets

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Placard

def set (b ε : ℝ) := Set.Icc ⌊-b / ε⌋ ⌊b / ε⌋

instance (b ε : ℝ) : Finite (set b ε) := by unfold set; infer_instance

variable {b ε x y : ℝ}

def box (e : 0 < ε) (h : |x| ≤ b) : set b ε :=
  ⟨⌊x / ε⌋, Int.floor_mono (by gcongr; exact (abs_le.mp h).1),
   Int.floor_mono (by gcongr; exact (abs_le.mp h).2)⟩

theorem approx {bx : |x| ≤ b} {by_ : |y| ≤ b} {e : 0 < ε}
    (h : box e bx = box e by_) : x ≤ y + ε := by
  rw [← div_le_div_iff_of_pos_right e,add_div,div_self e.ne']
  apply (Int.lt_floor_add_one _).le.trans
  rw [show ⌊x / ε⌋ = ⌊y / ε⌋ from congrArg Subtype.val h]
  gcongr
  exact Int.floor_le _

variable (z : Scenery)

abbrev R := set ((z.n : ℝ)^2) z.tix

abbrev Lot := {a : z.Col | commonPrice a < (z.n : ℝ)^2}

instance : Finite (Lot z) :=
  (baskets ..).to_subtype

/-- Widths, two band endpoints, benchmarks, columns and order. -/
abbrev Code := (z.Lane → R z) × (R z × R z) × (R z × R z) ×
  (z.Pad → Lot z) × Fin (z.n^2+1)

structure Bid where
  f : Flyer z
  bound : f.Box
  i : z.Item
  print : f.Print i.sku 0
  e : |i.e| ≤ (z.n : ℝ)^2
  h : |i.h| ≤ (z.n : ℝ)^2

variable {z}

def code (x : Bid z) : Code z :=
  (fun a => box z.tix_pos (x.bound.width a),
   (box z.tix_pos x.bound.a, box z.tix_pos x.bound.b),
   (box z.tix_pos x.e, box z.tix_pos x.h),
   fun j => ⟨x.f.A j, x.bound.price j⟩,
   ⟨x.f.s.m z.n, Nat.lt_succ_of_le (by exact_mod_cast x.bound.order)⟩)

/-- The winner's item covers the whole code cell. -/
theorem cover {x y : Bid z} (h : code y = code x) :
    x.f.Print y.i.sku z.tix ∧ x.i.e ≤ y.i.e + z.tix ∧ y.i.h ≤ x.i.h + z.tix := by
  simp only [code,Prod.mk.injEq,Fin.mk.injEq] at h
  obtain ⟨w,⟨a,b⟩,⟨en,ht⟩,cols,m⟩ := h
  refine ⟨⟨fun i => ?_,?_⟩,approx en.symm,approx ht⟩
  · exact ((y.print.width i).trans_eq (add_zero _)).trans (approx (congrFun w i))
  obtain ⟨d,s,ok,u,l,stripes⟩ := y.print.tag
  rw [← m, ← show y.f.A = x.f.A from
    funext fun j => congrArg Subtype.val (congrFun cols j)]
  refine ⟨d,s,ok,?_,?_,stripes⟩
  · exact (u.trans_eq (add_zero _)).trans (approx a)
  · linarith [approx b.symm]

def program (z : Scenery) (b : ℕ) : Program where
  toScenery := z
  bits := b
  U := Set.range (@code z)
  item c := c.property.choose.i

theorem works (z : Scenery) (b : ℕ) : (program z b).Retail := by
  intro f h i pf e t
  let x : Bid z := ⟨f,h,i,pf,e,t⟩
  let c : Set.range (@code z) := ⟨code x,x,rfl⟩
  exact ⟨c,cover (x := x) c.property.choose_spec⟩

end Placard

open NSA

theorem choreography [Spectrum.WAPI] :
    Choreography (fun z => Transfer.Prog.readProp ((_ : PUnit.{1}) × Program) (fun ρ => Program.Retail (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty z)) := by
  intro z _
  (suffices q0 : ∀ (b : ℕ) (z : Scenery), ∃ q, q.toScenery = z ∧ q.bits = b ∧ Program.Retail q from (by
      set_option backward.isDefEq.respectTransparency false in
      have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 runbits q2) => have q25 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q23 := (fun
        (q6 : ShelfModel.Sample → Scenery) (q7 : Rep q4.stage z q6) => have q18 := (fun (q8 : Hy Program) (q9 : Reidx q4.stage) (q10 : ShelfModel.Sample → Program) (q11 : Rep q9.stage q8 q10) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => Program) (fixed Program) _ q8 _ q10 (@Transfer.Prog.models_empty q9.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (Choreography._proof_1 q8) _ q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _
        (Choreography._proof_2 q8) _ q12 :); have q15 := (Transfer.tr_eq _ _ _ _ _ _ q14 (Rep.reidx (Rep.reidx q3 q4) q9) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => Program.Retail ρ.2) _ _ q12 :); (Transfer.tr_and _ _ _ _
        (Transfer.tr_eq _ _ _ _ _ _ q13 (Rep.reidx q7 q9)) (Transfer.tr_and _ _ _ _ q15 q16) :) :); have q19 := (@Transfer.tr_ex q4.stage (fixed Program) (fun i => Program) (fun q => Transfer.Prog.read ((_ : PUnit.{1}) × Program) (fun ρ =>
        Scenery) (fun ρ => ρ.2.toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed Scenery) (Choreography._proof_1 q) = z ∧ Transfer.Prog.read ((_ : PUnit.{1}) × Program) (fun ρ => ℕ)
        (fun ρ => ρ.2.bits) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed ℕ) (Choreography._proof_2 q) = runbits ∧ Transfer.Prog.readProp ((_ : PUnit.{1}) × Program) (fun ρ =>
        Program.Retail ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q)) (fun i q => q.toScenery = q6 i ∧ q.bits = q2 (q4.run i) ∧ Program.Retail q) (@Transfer.tr_std q4.stage
        (Type 2) Program) q18 :); have q21 := (fun (q20 : ShelfModel.Sample) => q0 (q2 (q4.run q20)) (q6 q20) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q19 q21) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage (Type 2) Scenery) q23 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :)
      exact Transfer.doneClose _ _ q29); rename_i qc0; clear z qc0; intro b z)
  exact ⟨Placard.program z b,rfl,rfl,Placard.works z b⟩

end OAI.NumberTheory.EllipticRank.Casting
