-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Split
public import OAI.NumberTheory.EllipticRank.HX.Tail

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open IPred

/-- One-coordinate splitting inequalities for the score,
  telescoped over coordinates. -/
theorem Score.fragment_bound {v : Form p} (h : Score v) (a : p.Seat)
    (U : (a.pow I).X.Sub) :
    v (a.pow I) U ≤ Scale.sum fun i => v a (U.fragment i) := by
  have hv : Legal v := h.legal
  have e := sum_before (hf := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (hv J) (legal_auto (Seat.pow a I) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_tail J) (legal_auto I J)) (plot_proof
    fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a_2 => legal_auto a.X J_1)) (legal_auto U J)) a_1)) fun q : IPred I => v (a.pow I) (U.tail q)
  rw [U.tail_emptyP (hA := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a.X J), U.tail_fullP,h.bot, sub_zero] at e
  rw [← e]
  refine Scale.sum_mono (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (hv J) (legal_auto (Seat.pow a I) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_tail J)
                              (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a_2 => legal_auto a.X J_1)) (legal_auto U J)) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ =>
                              ρ.1.2 → Prop) (fun ρ => before₀ ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                              (GermKit.U.standard Type) Transfer.Prog.empty I) J) a_1))))) (Plot.app (Plot.app (hv J) (legal_auto (Seat.pow a I) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_tail J) (legal_auto I J))
    (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a_2 => legal_auto a.X J_1)) (legal_auto U J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ρ.2) × (ρ.1.2 → Prop)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ j =>
    j = ρ.1.2 ∨ ρ.2 j) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) J) a_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ => before₀ ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2)
    (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) J) a_1))))))) (by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (hv J) (legal_auto a J)) (Plot.app (Plot.app
    (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_fragment J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a_2 => legal_auto a.X J_1)) (legal_auto U J)) a_1)) fun i => ?_
  rw [U.tail_plus (hA := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a.X J), sub_le_iff_le_add']
  exact h.split (.eval a i) _

abbrev row (a : I → p.Seat) := Πₕ i, (a i).X

/-- A packing splits with compatible projections. -/
structure Packing (a : I → p.Seat) (b : p.Seat) (f : row a ⟶ₕ b.X) : Prop where
  legal : Legal a
  single (i) : Moves (a i) b (f.comp (Hom.single (fun i => (a i).X) i))
  eval (i) : ∃ r, Moves b (a i) r ∧ r.comp f = Hom.eval (fun i => (a i).X) i

variable {a : I → p.Seat} {b : p.Seat} {f : row a ⟶ₕ b.X}

theorem Packing.pow (c : p.Seat) :
    Packing (fun _ => c) (c.pow I) (Hom.id _) where
  legal := by exact fun I_1 => plot_fun fun J r x a => legal_auto c J
  single i := by simpa using Moves.single c i
  eval i := ⟨_,Moves.eval c i,by simp⟩

/-- Score additivity for packing. Here one-coordinate splits are exact
  due to product structure and `split_eq`. -/
theorem Score.pack {v : Form p} (h : Score v) (k : Packing a b f)
    (U : ∀ i, (a i).X.Sub) (hU : Legal U) :
    v b (f.image (.pi U)) = Scale.sum fun i => v (a i) (U i) := by
  have ha : Legal a := k.legal
  let T := HX.Obj.Sub.pi U
  have hv : Legal v := h.legal
  have e := sum_before (hf := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (hv J) (legal_auto b J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (row a) J)) (legal_auto b.X J))
    (legal_auto f J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_tail J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)) (plot_fun fun J_1 r x a_2 => Plot.app (Seat.legal_X p J_1) (Plot.app (ha J_1) a_2)))
    (legal_auto T J)) a_1))) fun q : IPred I => v b (f.image (T.tail q))
  rw [T.tail_emptyP (hA := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Seat.legal_X p J) (Plot.app (ha J) a_1)),T.tail_fullP,Hom.image_bot,h.bot,sub_zero] at e
  refine e.symm.trans (congrArg Scale.sum (funext fun i => ?_))
  obtain ⟨r,hr,w⟩ := k.eval i
  have x : r.image (f.image (T.tail (before i))) = U i := by
    rw [←Hom.image_comp,w]
    exact HX.Obj.Sub.fragment_pi (hA := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Seat.legal_X p J) (Plot.app (ha J) a_1)) (hU := by exact fun I => hU I) U i
  have s := h.split_eq hr (k.single i)
    (by rw [←Hom.comp_assoc,w]; ext; (rename_i p4_1 p4_2 p4_3; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.eval (fun i => (a i).X) i) (Hom.single (fun i => (a i).X) i) p4_3) (Hom.eval_single_self (id
      fun I_1 => plot_fun fun J r x a_1 => Plot.app (Seat.legal_X p J) (Plot.app (ha J) a_1))))) (Hom.id_apply p4_3)) (eq_self p4_3))))
    (f.image (T.tail (before i))) (by
      rw [x,Hom.image_comp]
      exact f.image_mono (HX.Obj.Sub.inject_tail_pi (hA := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Seat.legal_X p J) (Plot.app (ha J) a_1)) (hU := by exact fun I => hU I) U i))
  rw [x, ← Hom.image_inf_preimage,Hom.ker,← Hom.preimage_comp,w] at s
  rw [T.tail_plus (hA := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Seat.legal_X p J) (Plot.app (ha J) a_1)),sub_eq_iff_eq_add']
  exact s

theorem Score.pi {v : Form p} (h : Score v) (c : p.Seat)
    (U : I → c.X.Sub) (hU : Legal U) :
    v (c.pow I) (.pi U) = Scale.sum fun i => v c (U i) := by
  simpa only [Hom.id_image] using h.pack (hU := by exact fun I => hU I) (Packing.pow c) U

theorem Score.pow {v : Form p} (h : Score v) (c : p.Seat)
    (U : c.X.Sub) (T : NSA.Obj.{0}) [z.G.Small T] :
    v (c.pow T) (U.pow T) = z.G.res (hcard T) * v c U := by
  rw [HX.Obj.Sub.pow,h.pi (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J) c (fun _ => U),Scale.sum_const]

theorem Packing.injective (k : Packing a b f) : f.Injective := by
  have ha : Legal a := k.legal
  rw [Hom.injective_iff]
  intro x hx
  ext i
  obtain ⟨r, _, e⟩ := k.eval i
  exact Eq.mpr (id (congrArg (Eq (Obj.El.eval x i)) (Obj.El.eval_zero i)))
          (Eq.mp
            (congrArg (Eq (Obj.El.eval x i))
              (Eq.trans (Hom.comp_apply r f x) (Eq.trans (congrArg (Hom.apply r) hx) (Hom.apply_zero r))))
            (congrArg (fun g => Hom.apply g x) (Eq.symm e)))

theorem Packing.comp {c : p.Seat} {g : b.X ⟶ₕ c.X} {r : c.X ⟶ₕ b.X}
    (k : Packing a b f) (hg : Moves b c g) (hr : Moves c b r)
    (e : r.comp g = Hom.id _) : Packing a c (g.comp f) where
  legal := k.legal
  single i := by rw [Hom.comp_assoc]; exact hg.comp (k.single i)
  eval i := by
    obtain ⟨s,hs,w⟩ := k.eval i
    exact ⟨_,hs.comp hr,by rw [Hom.comp_assoc, ← Hom.comp_assoc r, e]; simpa using w⟩
