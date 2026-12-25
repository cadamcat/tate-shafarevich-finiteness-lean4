-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage
public import OAI.NumberTheory.RankCircuits.Rectangle.Notch
public import OAI.NumberTheory.RankCircuits.HX.BarExact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Plates
variable {plain : Bool} (z : Plates plain)

/-- Tail at order i -/
def tailY (s : Slot) (p : HPrime) (m : Mode) (i : ℕˢ) : (z.Y s p m).Sub :=
  (z.resY s (z.notch s i) p m).ker

theorem legal_tailY : Legal z.tailY := by unfold tailY; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Hom.legal_ker J_3)
                                            (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                            (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3)
                                            (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × Stamp) × ℕ) × ℕ) (fun ρ => Stamp)
                                            (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Stamp) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stamp) (fun ρ => ℕ)
                                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                            (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (legal_auto z.n J_3)) ‹Plot x_3›))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                            (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
  (Plot.app (Plot.app (Plot.app (legal_resY z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
  (Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × Stamp) × ℕ) × ℕ) (fun ρ => Stamp) (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Stamp) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × Stamp) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (legal_auto z.n J_3)) ‹Plot x_3›))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))

variable [HotPage z] {s : Slot} {p : HPrime} {m : Mode}
variable (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
include hs hp hm

theorem tailY_full {i} (h : s.m z.n ≤ i) : z.tailY s p m i = ⊥ := by
  rw [tailY, z.notch_full s h, z.resY_self hs hp hm]
  ext; simp


theorem tailY_anti {i j} (h : i ≤ j) : z.tailY s p m j ≤ z.tailY s p m i := by
  intro _ x hx
  rw [tailY, ← z.resY_comp hs (z.notch_le s j) hp hm (z.notch_mono s h),
    Hom.mem_ker, Hom.comp_apply, Hom.mem_ker.mp hx, Hom.apply_zero]

theorem fly_tailY {n A} (hn : z.Valid n) (h : z.Flies s p m n A) (i) :
    (z.fly s p m n A).image (z.tailY s p m i) ≤ z.tailY s p n i := by
  intro _ x hx
  obtain ⟨y,hy,rfl⟩ := Hom.mem_image.mp hx
  rw [tailY, Hom.mem_ker, ← Hom.comp_apply, z.resY_fly hs (z.notch_le ..) hp hm hn h,
    Hom.comp_apply, Hom.mem_ker.mp hy, Hom.apply_zero]

end Plates
end OAI.NumberTheory.RankCircuits.Square
