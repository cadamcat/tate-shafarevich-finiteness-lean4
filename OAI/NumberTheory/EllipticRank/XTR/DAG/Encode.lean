-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Form
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Decode

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {n a : ℤˢ} (mn : FitsZ G n)

theorem form_reads {z : ZSeg 0 n → V.Sector} {X : O.Flag}
    (lz : Legal z) (tz : ∀ j, v.Tight (z j)) (b : X.ZOn a (a+n))
    (e : ∀ j, v.pass (z j) = X.cut (a + ZSeg.val j : ℤˢ)) :
    v.Reads (v.form mn n z) n a X := by
  have := mn.seg
  have := (mn.mono v.fine).seg
  have := mn.ne
  have r := v.ready_form mn mn.nn lz
  have c : v.clean (v.form mn n z) := fun i =>
    v.tight_join (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_gate v J) (legal_auto n J)) (legal_auto i J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2))
                       (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ)
                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) n) J) ‹Plot x›))) (Plot.app (lz J) ‹Plot x›)) (fun j => tight_gate (tz j) _ _ _)
  refine ⟨r,c,b,fun i => ?_⟩
  rcases le_or_gt i 0 with lo|lo
  · rw [r.below lo,v.pass_north]
    exact (b.steps.below (by linarith)).symm
  rcases lt_or_ge n i with hi|hi
  · rw [r.above hi,v.pass_south]
    exact (b.steps.empty _ (by linarith)).symm
  apply le_antisymm
  · refine v.pass_join_le (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_gate v J) (legal_auto n J)) (legal_auto i J)) (Transfer.Prog.plot_read
                                ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto
                                (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) n) J) ‹Plot x›))) (Plot.app (lz J) ‹Plot x›)) (fun j => tight_gate
      (tz j) _ _ _) ?_
    intro j
    rw [gate_of (tz j).1 (tz j).2.1 _ _ lo]
    split
    · next h => rw [e]; exact b.steps.anti (by linarith [h.1])
    · rw [v.pass_south]; exact bot_le
  · let j := ZSeg.mk i lo.le hi
    have ji : ZSeg.val j = i := by simp [j]
    have u := v.le_form mn n z i j
    rw [ji, gate_of (tz j).1 (tz j).2.1 _ _ lo,if_pos ⟨le_rfl,hi⟩] at u
    simpa only [e,ji] using v.pass_mono (tz j) (c i) u

include mn

theorem encode {I : NSA.Obj.{0}} [Testable I] {X : I → O.Flag}
    (l : Legal X) (h : ∀ u, (X u).ZOn a (a+n)) :
    ∃ x : I → ℤˢ → V.Sector, Legal x ∧ ∀ u, v.Reads (x u) n a (X u) := by
  have s := mn.seg
  have := Scale.Small.testable G (ZSeg 0 n)
  obtain ⟨z,lz,t,e⟩ := v.onto (y := fun p : I ×ᵢ ZSeg 0 n =>
    (X (ifst p)).cut (a + ZSeg.val (isnd p) : ℤˢ)) (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Flag.legal_cut J) (legal_auto O J)) (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 n)) J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty a) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) n) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 n)) J) ‹Plot x›)))))))))
  exact ⟨(fun u => v.form mn n (fun j => z (ipair u j))),by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_form v J) (legal_auto n J)) (plot_proof fun i => mn)) (legal_auto n J)) (plot_fun
                                                              fun J_1 r x_1 a => Plot.app (lz J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
                                                              (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                              (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                              (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 n)) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))),
    fun u => v.form_reads mn (by exact fun I_1 => plot_fun fun J r x a => Plot.app (lz J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 n)) u) J) ‹Plot x›))) (fun _ => t _) (h u) (fun j => by simp [e])⟩

end OAI.NumberTheory.RankCircuits.XTR.Vertical
