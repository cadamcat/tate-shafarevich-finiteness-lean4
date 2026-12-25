-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Zip
public import OAI.NumberTheory.RankCircuits.HX.Join

/-!
# Combining scores
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

section
variable {I : NSA.Obj.{0}} [G.Small I] {w : I → ℝˢ} {u : I → V.Sub}

def spanCuts (w : I → ℝˢ) (u : I → V.Sub) (t : ℝˢ) : V.Sub :=
  ⋁ₕ i, if t ≤ w i then u i else ⊥

theorem legal_spanCuts : Legal (@spanCuts G κ C) := by unfold spanCuts; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 =>
                                                         plot_fun fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_join J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                                         (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (plot_proof fun i => x_2 (ieval r_2 (ieval r_3
                                                         (ieval r_4 i))))) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                                         (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_fun fun J_6 r_5 x_6 a_6 => plot_ite (Transfer.Prog.plot_readProp
  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_6) (Plot.app (Plot.asLegal a_5 J_6)
  (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) (Plot.app (Plot.app (Plot.asLegal a_3 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))) a_6)))
  (Plot.app (Plot.app (Plot.asLegal a_4 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))) a_6) (Plot.app (Sub.legal_bot J_6) (Plot.app (Plot.asLegal a J_6) (Plot.app (legal_ieval_const r J_6)
  (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))))

theorem spanCuts_le {t : ℝˢ} {p : V.Sub}
    (lw : Legal w) (lu : Legal u) :
    spanCuts w u t ≤ p ↔ ∀ i, t ≤ w i → u i ≤ p := by
  rw [spanCuts,Sub.join_le_iff (hU := by exact fun I_1 => plot_fun fun J r x a => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                           (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) J) (Plot.app (lw J) a))) (Plot.app (lu J) a) (legal_auto ⊥ J))]; refine forall_congr' fun i => ?_
  by_cases h : t ≤ w i <;> simp [h]

theorem spanCuts_grained (s : Grain G) (h : ∀ i, w i ∈ s) (g : Sub.join u = ⊤)
    (lw : Legal w) (lu : Legal u) :
    Grained (spanCuts w u) s where
  le k := (spanCuts_le (lw := by exact fun I => lw I) (lu := by exact fun I => lu I) ..).mpr fun i hi => (spanCuts_le (lw := by exact fun I => lw I) (lu := by exact fun I => lu I) ..).mp le_rfl i (k _ (h i) hi)
  full k := top_unique (g ▸ Sub.join_le (hU := by exact fun I => lu I) fun i =>
    (spanCuts_le (lw := by exact fun I => lw I) (lu := by exact fun I => lu I) ..).mp le_rfl i (k _ (h i)))
  empty k := bot_unique ((spanCuts_le (lw := by exact fun I => lw I) (lu := by exact fun I => lu I) ..).mpr fun i hi =>
    (not_le.mpr (k _ (h i)) hi).elim)

variable [Nonempty I]

/-- Generate a flag by labels on subspaces spanning V. -/
def span (w : I → ℝˢ) (u : I → V.Sub)
    (m : ∀ i, G.Mod (w i)) (g : Sub.join u = ⊤)
    (lw : Legal w) (lu : Legal u) : V.Flag :=
  make (l := by exact fun I_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_spanCuts I_1) (legal_auto V I_1)) (legal_auto I I_1)) (plot_proof fun i => ‹Scale.Small G I›)) (lw I_1)) (lu I_1)) (Grain.image
    (l := by exact fun I => lw I) w m) (spanCuts w u)
    (spanCuts_grained (lw := by exact fun I => lw I) (lu := by exact fun I => lu I) _ (fun i => Grain.mem_image.mpr ⟨i,rfl⟩) g)

theorem legal_span : Legal (@span G κ C) := by unfold span; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                 (Arr ↑J_1 ↑J)) (x_1 : NSA.Obj.El ↑J_1 → Obj) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : ∀ (j : NSA.Obj.El ↑J_2), Scale.Small G (x_1
                                                 (ieval r_1 j))) (a_2 : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3 : ∀ (j : NSA.Obj.El ↑J_3), Nonempty (NSA.Obj.El (x_1 (ieval r_1 (ieval r_2 j)))))
                                                 (a_3 : Plot x_3) => plot_fun fun (J_4 : Probe) (r_3 : NSA.Obj.El (Arr ↑J_4 ↑J_3)) (x_4 : (j : NSA.Obj.El ↑J_4) → NSA.Obj.El (x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) → NSA.Obj.El (fixed ℝ))
                                                 (a_4 : Plot x_4) => plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El (Arr ↑J_5 ↑J_4)) (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))) → Obj.Sub
                                                 (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (a_5 : Plot x_5) => plot_fun fun (J_6 : Probe) (r_5 : NSA.Obj.El (Arr ↑J_6 ↑J_5)) (x_6 : ∀ (j : NSA.Obj.El ↑J_6)
                                                 (i : NSA.Obj.El (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))))), Scale.Mod G (x_4 (ieval r_4 (ieval r_5 j)) i)) (a_6 : Plot x_6) => plot_fun fun (J_7 : Probe)
                                                 (r_6 : NSA.Obj.El (Arr ↑J_7 ↑J_6)) (x_7 : ∀ (j : NSA.Obj.El ↑J_7), Sub.join (x_5 (ieval r_5 (ieval r_6 j))) = ⊤) (a_7 : Plot x_7) => plot_fun fun (J_8 : Probe) (r_7 : NSA.Obj.El
                                                 (Arr ↑J_8 ↑J_7)) (x_8 : ∀ (j : NSA.Obj.El ↑J_8), Legal (x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j)))))) (a_8 : Plot x_8) => plot_fun fun (J_9 : Probe) (r_8 : NSA.Obj.El
                                                 (Arr ↑J_9 ↑J_8)) (x_9 : ∀ (j : NSA.Obj.El ↑J_9), Legal (x_5 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j)))))) (a_9 : Plot x_9) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (legal_make J_9) (Plot.app (Plot.asLegal a J_9) (Plot.app (legal_ieval_const r J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9)
  (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Grain.legal_image J_9) (Plot.app (Plot.asLegal a_1 J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app
  (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (plot_proof fun (i : NSA.Obj.El ↑J_9) => x_2 (ieval r_2 (ieval r_3
  (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i))))))))) (plot_proof fun (i : NSA.Obj.El ↑J_9) => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i)))))))) (Plot.app
                                                          (Plot.asLegal a_4 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9)
                                                            (Plot.app (legal_ieval_const r_8 J_9)
                                                            (plot_id J_9)))))))) (plot_proof fun (i : NSA.Obj.El ↑J_9) => x_6 (ieval r_6 (ieval r_7 (ieval r_8 i))))) (plot_proof fun (i : NSA.Obj.El ↑J_9) => (fun {I : Obj} (w : NSA.Obj.El I → NSA.Obj.El (fixed ℝ)) (lw : Legal w) (I_1 : Probe) => lw I_1) (x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i)))))) (x_8 (ieval r_8 i))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_spanCuts J_9) (Plot.app (Plot.asLegal a J_9) (Plot.app (legal_ieval_const r J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))))))) (Plot.app (Plot.asLegal a_1 J_9) (Plot.app (legal_ieval_const r_1 J_9) (Plot.app (legal_ieval_const r_2 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))))) (plot_proof fun (i : NSA.Obj.El ↑J_9) => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i))))))))) (Plot.app (Plot.asLegal a_4 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) (Plot.app (Plot.asLegal a_5 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9)))))))) (plot_proof fun (i : NSA.Obj.El ↑J_9) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} {I : Obj} [Scale.Small G I] [Nonempty (NSA.Obj.El I)] (w : NSA.Obj.El I → NSA.Obj.El (fixed ℝ)) (u : NSA.Obj.El I → Obj.Sub V) (m : ∀ (i : NSA.Obj.El I), Scale.Mod G (w i)) (g : Sub.join u = ⊤) (lw : Legal w) (lu : Legal u) => spanCuts_grained (Grain.image w m ((fun {I : Obj} (w : NSA.Obj.El I → NSA.Obj.El (fixed ℝ)) (lw : Legal w) (I_1 : Probe) => lw I_1) w lw)) (fun (i : NSA.Obj.El I) => Grain.mem_image.mpr (Exists.intro i rfl)) g ((fun {I : Obj} (w : NSA.Obj.El I → NSA.Obj.El (fixed ℝ)) (lw : Legal w) (I_1 : Probe) => lw I_1) w lw) ((fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} {I : Obj} (u : NSA.Obj.El I → Obj.Sub V) (lu : Legal u) (I_1 : Probe) => lu I_1) u lu)) (x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i)))))) (x_5 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i))))) (x_6 (ieval r_6 (ieval r_7 (ieval r_8 i)))) (x_7 (ieval r_7
                                                          (ieval r_8 i))) (x_8 (ieval r_8 i)) (x_9 i))) (plot_proof fun (i : NSA.Obj.El ↑J_9) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} {V : HX.Obj C} {I : Obj} [inst : Scale.Small G I] (w : NSA.Obj.El I → NSA.Obj.El (fixed ℝ)) (u : NSA.Obj.El I → Obj.Sub V) (lw : Legal w) (lu : Legal u) (I_1 : Probe) => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_spanCuts I_1) (legal_auto V I_1)) (legal_auto I I_1)) (plot_proof fun (i : NSA.Obj.El ↑I_1) => inst)) (lw I_1)) (lu I_1)) (x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i)))))) (x_5 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 i))))) (x_8 (ieval r_8 i)) (x_9 i))

theorem cut_span_le {m g lw lu t p} :
    (span w u m g lw lu).cut t ≤ p ↔ ∀ i, t ≤ w i → u i ≤ p :=
  spanCuts_le lw lu

theorem span_on {s : Grain G} (h : ∀ i, w i ∈ s) {m g lw lu} :
    (span w u m g lw lu).On s :=
  spanCuts_grained s h g lw lu

theorem span_le {X : V.Flag} {m g lw lu} :
    span w u m g lw lu ≤ X ↔ ∀ i, u i ≤ X.cut (w i) :=
  ⟨fun h i => cut_span_le.mp (h (w i)) i le_rfl,
   fun h _ => cut_span_le.mpr fun i hi => (h i).trans (X.antitone hi)⟩

end

/-! ## Combining -/

structure CanCombine (G : Scale) (f : ℝˢ → ℝˢ → ℝˢ) : Prop where
  mono {x y x' y'} : x ≤ x' → y ≤ y' → f x y ≤ f x' y'
  mod {x y} : G.Mod x → G.Mod y → G.Mod (f x y)
  legal : Legal f

namespace Rect

abbrev grid (s r : Grain G) := s.index ×ᵢ r.index

variable {s r : Grain G}

def x (p : grid s r) := s.weight (ifst p)
def y (p : grid s r) := r.weight (isnd p)

@[simp] theorem x_mem (p : grid s r) : x p ∈ s := Grain.weight_mem _
@[simp] theorem y_mem (p : grid s r) : y p ∈ r := Grain.weight_mem _
theorem x_mod (p : grid s r) : G.Mod (x p) := s.mod (x_mem _)
theorem y_mod (p : grid s r) : G.Mod (y p) := r.mod (y_mem _)

theorem exists_xy {a b} (ha : a ∈ s) (hb : b ∈ r) :
    ∃ p : grid s r, x p = a ∧ y p = b := by
  obtain ⟨i,rfl⟩ := Grain.exists_weight_eq ha
  obtain ⟨j,rfl⟩ := Grain.exists_weight_eq hb
  exact ⟨ipair i j, by simp [x,y]⟩

instance : Nonempty (grid s r) := (exists_xy s.lo_mem r.lo_mem).nonempty

def lo (X Y : V.Flag) (p : grid s r) := X.cut (x p) ⊓ Y.cut (y p)

theorem legal_lo : Legal (@lo G κ C) := by unfold lo; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_fun
                                             fun J_5 r_4 x_5 a_5 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
  (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.app (Plot.app (legal_cut J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5)
  (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_3 J_5) (Plot.app
  (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ =>
  Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5)
  (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
  (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type)
  (legal_auto Transfer.Prog.empty J_5) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app
  (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                                      (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                                        (plot_id J_5)))))))))))) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))))) a_5)))))) (Plot.app (Plot.app (Plot.app (legal_cut J_5) (Plot.app (Plot.asLegal a J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Plot.app (Plot.asLegal a_4 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_5) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read
  ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_1 J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
    (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
    (plot_id J_5)))))))))))) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J_5) (Plot.app (Grain.legal_points J_5) (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))))) a_5)))))

theorem join_lo {X Y : V.Flag} (hx : X.On s) (hy : Y.On r) :
    (⋁ₕ p : grid s r, lo X Y p) = ⊤ := by
  obtain ⟨p,a,b⟩ := exists_xy s.lo_mem r.lo_mem
  exact top_unique (le_trans (by simp [lo,a,b,hx.low le_rfl,hy.low le_rfl])
    (Sub.le_join _ p))

end Rect

open Rect
variable {X Y : V.Flag} {f : ℝˢ → ℝˢ → ℝˢ} {s r : Grain G}

def combineVia (h : CanCombine G f) (hx : X.On s) (hy : Y.On r) : V.Flag :=
  have := h.legal
  span (lw := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (this J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                   ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                   (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
                   (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index s)) (Grain.index r)) J) a))))) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred r.points)) J) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index s)) (Grain.index r)) J) a)))))
    (lu := by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_lo J) (legal_auto V J)) (legal_auto s J)) (legal_auto r J)) (legal_auto X J)) (legal_auto Y J)) a) (fun p => f (x p)
    (y p)) _ (fun _ => h.mod (x_mod _) (y_mod _)) (join_lo hx hy)

set_option maxRecDepth 100000 in
theorem legal_combineVia : Legal (@combineVia G κ C) := by unfold combineVia; (set_option backward.isDefEq.respectTransparency false in
                                                                                        let q17 := fixed ℝ
                                                                                        let q19 := internalSpace Dyn
                                                                                        let q20 := Space.hom q19 (Space.hom q19 q19)
                                                                                        let q33 := trivialSpace Unit
                                                                                        have q52 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                                        let q53 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q17
                                                                                        let q59 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                                                        let q61 := fun (ρ : Sigma q59) => Subtype ρ.2
                                                                                        let q70 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 × ρ.2
                                                                                        have q175 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                                        have q366 := @CanCombine.legal G
                                                                                        have q370 := fun {q367 : Grain G} {q368 : Grain G} => @Scale.instSmallProdObj _ _ _ (@Grain.instSmallIndex G q367) (@Grain.instSmallIndex G q368)
                                                                                        have q371 := @instNonemptyElGrid G
                                                                                        have q378 := fun {q372 : NSA.Obj.El q17 → NSA.Obj.El q17 → NSA.Obj.El q17} {q373 : Grain G} {q374 : Grain G} (q375 : CanCombine G q372)
                                                                                          (q376 : NSA.Obj.El (grid q373 q374)) => CanCombine.mod q375 (@x_mod G q373 q374 q376) (@y_mod G q373 q374 q376)
                                                                                        have q379 := @join_lo G κ C
                                                                                        have q413 : (∀ {q380 : NSA.Obj.El q17 → NSA.Obj.El q17 → NSA.Obj.El q17} {q381 q382 : Grain G}, Legal q380 → ∀ (q384 : Probe), Plot fun
                                                                                          (i : NSA.Obj.El q384.obj) (p : NSA.Obj.El (grid q381 q382)) => q380 (x p)
                                                                                          (y p)) := fun {q380 : NSA.Obj.El q17 → NSA.Obj.El q17 → NSA.Obj.El q17} {q381 : Grain G} {q382 : Grain G} (q383 : Legal q380) (q384 : Probe) =>
                                                                                          let q388 := (grid q381 q382 :); have q411 := (fun (q385 : Probe) (q386 : NSA.Obj.El (Arr q385.obj q384.obj))
                                                                                          (q387 : NSA.Obj.El q385.obj → NSA.Obj.El q388) (q389 : Plot q387) => have q392 := (fun (q390 : NSA.Obj.El q385.obj) => @ival._proof_1 q17
                                                                                          (HFinset.pred q381.points) (ifst (q387 q390)) :); have q393 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q59))))
                                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q59 (IPred q17) q53 (HFinset.pred q381.points)) q385 :); have q396 := (fun
                                                                                          (q394 : NSA.Obj.El q385.obj) => @ifst._proof_1 (Grain.index q381) (Grain.index q382) (q387 q394) :); have q397 := (@legal_auto _ _ _ q175
                                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                          (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index q381)) (Grain.index q382)) q385 :); have q398 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q396
                                                                                          (Transfer.Prog.plot_push _ q70 q397 q389) :); have q399 := (@Transfer.Prog.plot_push _ _ q61 (fun i => ISub (HFinset.pred q381.points)) _ (fun i =>
                                                                                          ifst (q387 i)) q393 q398 :); have q400 := (@Plot.app _ _ _ _ _ _ _ _ (q383 q385) (fun i => x (q387 i))
                                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q392 q399) :); have q403 := (fun (q401 : NSA.Obj.El q385.obj) => @ival._proof_1 q17 (HFinset.pred q382.points)
                                                                                          (isnd (q387 q401)) :); have q404 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q59)))) (Transfer.Prog.push
                                                                                          ((_ : PUnit.{1}) × Type) q59 (IPred q17) q53 (HFinset.pred q382.points)) q385 :); have q407 := (fun (q405 : NSA.Obj.El q385.obj) => @isnd._proof_1
                                                                                          (Grain.index q381) (Grain.index q382) (q387 q405) :); have q408 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q407
                                                                                          (Transfer.Prog.plot_push _ q70 q397 q389) :); have q409 := (@Transfer.Prog.plot_push _ _ q61 (fun i => ISub (HFinset.pred q382.points)) _ (fun i =>
                                                                                          isnd (q387 i)) q404 q408 :); (@Plot.app _ _ _ _ _ _ _ _ q400 (fun i => y (q387 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q403 q409) :) :);
                                                                                          (@plot_fun q384 (fun i => NSA.Obj.El q388) (fun i x => NSA.Obj.El q17) q19 q19 (fun i => instLawElInternalSpaceDyn q388) (fun i x =>
                                                                                             instLawElInternalSpaceDyn q17) (fun i p => q380 (x p) (y p)) q411 :)
                                                                                        have q434 : (∀ {q414 : HX.Obj C} {q415 q416 : Flag q414} {q417 q418 : Grain G} (q419 : Probe), Plot fun (i : NSA.Obj.El q419.obj) (p : NSA.Obj.El
                                                                                          (grid q417 q418)) => lo q415 q416 p) := fun {q414 : HX.Obj C} {q415 : Flag q414} {q416 : Flag q414} {q417 : Grain G} {q418 : Grain G} (q419 : Probe) =>
                                                                                          let q423 := (grid q417 q418 :); have q432 := (fun (q420 : Probe) (q421 : NSA.Obj.El (Arr q420.obj q419.obj))
                                                                                          (q422 : NSA.Obj.El q420.obj → NSA.Obj.El q423) (q424 : Plot q422) => have q425 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q414 q420 :);
                                                                                          have q426 := (@legal_auto _ _ _ (@Grain.instAllLegal G) q417 q420 :); have q427 := (Plot.app (Plot.app (@legal_lo G κ C q420) q425) q426 :);
                                                                                          have q428 := (@legal_auto _ _ _ (@Grain.instAllLegal G) q418 q420 :); have q429 := (@legal_auto _ _ _ (@instAllLegal G κ C q414) q415 q420 :);
                                                                                          have q430 := (@legal_auto _ _ _ (@instAllLegal G κ C q414) q416 q420 :); have q431 := (Plot.app (Plot.app (Plot.app q427 q428) q429) q430 :);
                                                                                          (Plot.app q431 q424 :) :); (@plot_fun q419 (fun i => NSA.Obj.El q423) (fun i x => Obj.Sub q414) q19 C.zoneSpace (fun i =>
                                                                                                                        instLawElInternalSpaceDyn q423) (fun i x => Sub.instLawZoneSpace) (fun i p => lo q415 q416 p) q432 :)
                                                                                        let q437 := Space.hom q33 (Space.hom q33 (space C))
                                                                                        let q440 := Space.hom q33 q437
                                                                                        let q443 := Space.hom q19 q440
                                                                                        let q446 := Space.hom q19 q443
                                                                                        let q449 := Space.hom q20 q446
                                                                                        let q452 := Space.hom (space C) q449
                                                                                        exact fun (q1 : Probe) => have q454 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                          have q451 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Flag (q4 (ieval q7 j))) (q9 : Plot q8) =>
                                                                                          have q448 := (fun (q10 : Probe) (q11 : NSA.Obj.El (Arr q10.obj q6.obj)) (q12 : (j : NSA.Obj.El q10.obj) → Flag (q4 (ieval q7 (ieval q11 j))))
                                                                                          (q13 : Plot q12) => have q445 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q10.obj))
                                                                                          (q16 : NSA.Obj.El q14.obj → NSA.Obj.El q17 → NSA.Obj.El q17 → NSA.Obj.El q17) (q18 : Plot q16) => have q442 := (fun (q21 : Probe) (q22 : NSA.Obj.El
                                                                                          (Arr q21.obj q14.obj)) (q23 : NSA.Obj.El q21.obj → Grain G) (q24 : Plot q23) => have q439 := (fun (q25 : Probe) (q26 : NSA.Obj.El
                                                                                          (Arr q25.obj q21.obj)) (q27 : NSA.Obj.El q25.obj → Grain G) (q28 : Plot q27) => have q436 := (fun (q29 : Probe) (q30 : NSA.Obj.El
                                                                                          (Arr q29.obj q25.obj)) (q31 : ∀ (j : NSA.Obj.El q29.obj), CanCombine G (q16 (ieval q22 (ieval q26 (ieval q30 j))))) (q32 : Plot q31) =>
                                                                                          have q365 := (fun (q34 : Probe) (q35 : NSA.Obj.El (Arr q34.obj q29.obj)) (q36 : ∀ (j : NSA.Obj.El q34.obj), On (q8 (ieval q11 (ieval q15 (ieval q22
                                                                                          (ieval q26 (ieval q30 (ieval q35 j))))))) (q23 (ieval q26 (ieval q30 (ieval q35 j))))) (q37 : Plot q36) => have q225 := (fun (q220 : Probe)
                                                                                          (q221 : NSA.Obj.El (Arr q220.obj q34.obj)) (q222 : NSA.Obj.El q220.obj) => have q223 := (@Grain.instSmallIndex G (q27 (ieval q30 (ieval q35
                                                                                          (ieval q221 q222)))) :); have q224 := (@Grain.instSmallIndex G (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q221 q222))))) :);
                                                                                          (@Scale.instSmallProdObj _ _ _ q224 q223 :) :); have q230 := (fun (q226 : Probe) (q227 : NSA.Obj.El (Arr q226.obj q34.obj))
                                                                                          (q228 : NSA.Obj.El q226.obj) => @instNonemptyElGrid G (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q227 q228))))) (q27 (ieval q30 (ieval q35
                                                                                          (ieval q227 q228)))) :); have q237 := (fun (q231 : Probe) (q232 : NSA.Obj.El (Arr q231.obj q34.obj)) (q233 : NSA.Obj.El q231.obj) => fun
                                                                                          (q234 : NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q232 q233))))) (q27 (ieval q30 (ieval q35 (ieval q232 q233)))))) =>
                                                                                          CanCombine.mod (q31 (ieval q35 (ieval q232 q233))) (@x_mod G _ _ q234) (@y_mod G _ _ q234) :); have q242 := (fun (q238 : Probe) (q239 : NSA.Obj.El
                                                                                          (Arr q238.obj q34.obj)) (q240 : ∀ (j : NSA.Obj.El q238.obj), On (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q239 j))))))) (q27
                                                                                          (ieval q30 (ieval q35 (ieval q239 j))))) (q241 : NSA.Obj.El q238.obj) => join_lo (q36 (ieval q239 q241)) (q240 q241) :); have q276 := (fun
                                                                                          (q243 : Probe) (q244 : NSA.Obj.El (Arr q243.obj q34.obj)) (q245 : NSA.Obj.El q243.obj) => fun (q246 : Probe) => have q273 := (fun (q247 : Probe)
                                                                                          (q248 : NSA.Obj.El (Arr q247.obj q246.obj)) (q249 : NSA.Obj.El q247.obj → NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q244 q245)))))
                                                                                          (q27 (ieval q30 (ieval q35 (ieval q244 q245)))))) (q250 : Plot q249) => have q251 := (CanCombine.legal (q31 (ieval q35 (ieval q244 q245))) q247 :);
                                                                                          have q254 := (fun (q252 : NSA.Obj.El q247.obj) => @ival._proof_1 q17 (HFinset.pred (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q244 q245))))).points)
                                                                                          (ifst (q249 q252)) :); have q255 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q59)))) (Transfer.Prog.push
                                                                                          ((_ : PUnit.{1}) × Type) q59 (IPred q17) q53 (HFinset.pred (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q244 q245))))).points)) q247 :);
                                                                                          have q258 := (fun (q256 : NSA.Obj.El q247.obj) => @ifst._proof_1 (Grain.index (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q244 q245))))))
                                                                                          (Grain.index (q27 (ieval q30 (ieval q35 (ieval q244 q245))))) (q249 q256) :); have q259 := (@legal_auto _ _ _ q175 (Transfer.Prog.push
                                                                                          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                          (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q244 q245))))))) (Grain.index (q27 (ieval q30
                                                                                          (ieval q35 (ieval q244 q245)))))) q247 :); have q260 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q258 (Transfer.Prog.plot_push _ q70 q259 q250) :);
                                                                                          have q261 := (@Transfer.Prog.plot_push _ _ q61 (fun i => ISub (HFinset.pred (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q244 q245))))).points)) _
                                                                                          (fun i => ifst (q249 i)) q255 q260 :); have q262 := (@Plot.app _ _ _ _ _ _ _ _ q251 (fun i => x (q249 i))
                                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q254 q261) :); have q265 := (fun (q263 : NSA.Obj.El q247.obj) => @ival._proof_1 q17 (HFinset.pred (q27
                                                                                          (ieval q30 (ieval q35 (ieval q244 q245)))).points) (isnd (q249 q263)) :); have q266 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option
                                                                                          (Sigma q59)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q59 (IPred q17) q53 (HFinset.pred (q27 (ieval q30 (ieval q35
                                                                                          (ieval q244 q245)))).points)) q247 :); have q269 := (fun (q267 : NSA.Obj.El q247.obj) => @isnd._proof_1 (Grain.index (q23 (ieval q26 (ieval q30
                                                                                          (ieval q35 (ieval q244 q245)))))) (Grain.index (q27 (ieval q30 (ieval q35 (ieval q244 q245))))) (q249 q267) :);
                                                                                          have q270 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q269 (Transfer.Prog.plot_push _ q70 q259 q250) :); have q271 := (@Transfer.Prog.plot_push _ _ q61
                                                                                          (fun i => ISub (HFinset.pred (q27 (ieval q30 (ieval q35 (ieval q244 q245)))).points)) _ (fun i => isnd (q249 i)) q266 q270 :);
                                                                                          (@Plot.app _ _ _ _ _ _ _ _ q262 (fun i => y (q249 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q265 q271) :) :); (@plot_fun q246 (fun i => NSA.Obj.El
                                                                                          (grid (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q244 q245))))) (q27 (ieval q30 (ieval q35 (ieval q244 q245)))))) (fun i x =>
                                                                                          NSA.Obj.El q17) q19 q19 (fun i => instLawElInternalSpaceDyn (grid (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q244 q245))))) (q27 (ieval q30
                                                                                          (ieval q35 (ieval q244 q245)))))) (fun i x => instLawElInternalSpaceDyn q17) (fun i p => q16 (ieval q22 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q244 q245))))) (x p) (y p)) q273 :) :); have q295 := (fun (q277 : Probe) (q278 : NSA.Obj.El (Arr q277.obj q34.obj))
                                                                                          (q279 : NSA.Obj.El q277.obj) => fun (q280 : Probe) => have q292 := (fun (q281 : Probe) (q282 : NSA.Obj.El (Arr q281.obj q280.obj))
                                                                                          (q283 : NSA.Obj.El q281.obj → NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q278 q279))))) (q27 (ieval q30 (ieval q35
                                                                                          (ieval q278 q279)))))) (q284 : Plot q283) => have q285 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q22
                                                                                          (ieval q26 (ieval q30 (ieval q35 (ieval q278 q279))))))))) q281 :); have q286 := (@legal_auto _ _ _ (@Grain.instAllLegal G) (q23 (ieval q26 (ieval q30
                                                                                          (ieval q35 (ieval q278 q279))))) q281 :); have q287 := (Plot.app (Plot.app (@legal_lo G κ C q281) q285) q286 :); have q288 := (@legal_auto _ _ _
                                                                                          (@Grain.instAllLegal G) (q27 (ieval q30 (ieval q35 (ieval q278 q279)))) q281 :); have q289 := (@legal_auto _ _ _ (@instAllLegal G κ C _) (q8
                                                                                          (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q278 q279)))))))) q281 :); have q290 := (@legal_auto _ _ _
                                                                                          (@instAllLegal G κ C _) (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q278 q279))))))) q281 :); have q291 := (Plot.app (Plot.app
                                                                                          (Plot.app q287 q288) q289) q290 :); (Plot.app q291 q284 :) :); (@plot_fun q280 (fun i => NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q278 q279))))) (q27 (ieval q30 (ieval q35 (ieval q278 q279)))))) (fun i x => Obj.Sub (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q22 (ieval q26
                                                                                          (ieval q30 (ieval q35 (ieval q278 q279)))))))))) q19 C.zoneSpace (fun i => instLawElInternalSpaceDyn (grid (q23 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q278 q279))))) (q27 (ieval q30 (ieval q35 (ieval q278 q279)))))) (fun i x => Sub.instLawZoneSpace) (fun i p => lo (q8 (ieval q11 (ieval q15
                                                                                          (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q278 q279)))))))) (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q278 q279))))))) p) q292 :) :); have q296 : (∀ (q38 : Probe) (q39 : NSA.Obj.El (Arr q38.obj q34.obj)) (q40 : ∀ (j : NSA.Obj.El q38.obj), On
                                                                                                                                   (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q39 j))))))) (q27 (ieval q30 (ieval q35
                                                                                                                                   (ieval q39 j))))), Plot q40 → Plot fun i => span (fun p => q16 (ieval q22 (ieval q26 (ieval q30 (ieval q35
                                                                                                                                   (ieval q39 i))))) (x p) (y p)) (fun p => lo (q8 (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30
                                                                                                                                   (ieval q35 (ieval q39 i)))))))) (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35
                                                                                                                                   (ieval q39 i))))))) p) ((fun i => q237 q38 q39 i) i) ((fun i => q242 q38 q39 q40 i) i) ((fun i =>
                                                                                                                                   q276 q38 q39 i) i) ((fun i => q295 q38 q39 i) i)) := (fun (q38 : Probe) (q39 : NSA.Obj.El
                                                                                          (Arr q38.obj q34.obj)) (q40 : ∀ (j : NSA.Obj.El q38.obj), On (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q39 j))))))) (q27
                                                                                          (ieval q30 (ieval q35 (ieval q39 j))))) (q41 : Plot q40) => have q42 := (Plot.app (@legal_ieval_const q38.obj q34.obj q39 q38) (plot_id q38) :);
                                                                                          have q43 := (Plot.app (@legal_ieval_const q34.obj q29.obj q35 q38) q42 :); have q44 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q38) q43 :);
                                                                                          have q45 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q38) q44 :); have q46 := (Plot.app (@legal_ieval_const q21.obj q14.obj q22 q38) q45 :);
                                                                                          have q47 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q38) q46 :); have q48 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q38) q47 :);
                                                                                          have q49 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q38) q48 :); have q50 := (Plot.app (@legal_span G κ C q38) (Plot.app
                                                                                          (Plot.asLegal q5 q38) q49) :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q38 :); have q56 := (fun
                                                                                          (q54 : NSA.Obj.El q38.obj) => @HFinset.pred._proof_1 q17 ((q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39 q54))))).points) :); have q57 := (Plot.app
                                                                                          (@Grain.legal_points G q38) (Plot.app (Plot.asLegal q24 q38) q45) :); have q58 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2)
                                                                                          (@legal_auto _ _ _ q52 q53 q38) q57 :); have q60 := (@Transfer.Prog.plot_push _ _ q59 _ _ (fun i => HFinset.pred (q23 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q39 i))))).points) (@legal_auto _ _ _ q52 q53 q38) (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q58) :); have q62 := (@Transfer.Prog.plot_push _ _
                                                                                          (fun ρ => Type) _ _ (fun i => Grain.index (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39 i)))))) q51 (Transfer.Prog.plot_readType _ q61 q60) :);
                                                                                          have q65 := (fun (q63 : NSA.Obj.El q38.obj) => @HFinset.pred._proof_1 q17 ((q27 (ieval q30 (ieval q35 (ieval q39 q63)))).points) :);
                                                                                          have q66 := (Plot.app (@Grain.legal_points G q38) (Plot.app (Plot.asLegal q28 q38) q44) :); have q67 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                          Finset ρ.2) (@legal_auto _ _ _ q52 q53 q38) q66 :); have q68 := (@Transfer.Prog.plot_push _ _ q59 _ _ (fun i => HFinset.pred (q27 (ieval q30
                                                                                          (ieval q35 (ieval q39 i)))).points) (@legal_auto _ _ _ q52 q53 q38) (@Transfer.Prog.plot_read _ _ _ _ _ _ q65 q67) :);
                                                                                          have q69 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (q27 (ieval q30 (ieval q35 (ieval q39 i))))) q62
                                                                                          (Transfer.Prog.plot_readType _ q61 q68) :); have q71 := (@Plot.app _ _ _ _ _ _ _ _ q50 (fun i => grid (q23 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q39 i))))) (q27 (ieval q30 (ieval q35 (ieval q39 i))))) (Transfer.Prog.plot_readType _ q70 q69) :); have q75 := (fun
                                                                                          (q72 : NSA.Obj.El q38.obj) => have q73 := (@Grain.instSmallIndex G (q27 (ieval q30 (ieval q35 (ieval q39 q72)))) :);
                                                                                          have q74 := (@Grain.instSmallIndex G (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39 q72))))) :); (@Scale.instSmallProdObj _ _ _ q74 q73 :) :);
                                                                                          have q76 := (@Plot.app _ _ _ _ _ _ _ _ q71 q75 (@plot_proof q38 _ q75) :); have q79 := (fun (q77 : NSA.Obj.El q38.obj) => @instNonemptyElGrid G (q23
                                                                                          (ieval q26 (ieval q30 (ieval q35 (ieval q39 q77))))) (q27 (ieval q30 (ieval q35 (ieval q39 q77)))) :); have q80 := (@Plot.app _ _ _ _ _ _ _ _ q76 q79
                                                                                          (@plot_proof q38 _ q79) :); have q124 := (fun (q81 : Probe) (q82 : NSA.Obj.El (Arr q81.obj q38.obj)) (q83 : (j : NSA.Obj.El q81.obj) → NSA.Obj.El
                                                                                          (grid (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39 (ieval q82 j)))))) (q27 (ieval q30 (ieval q35 (ieval q39 (ieval q82 j)))))))
                                                                                          (q84 : Plot q83) => have q85 := (Plot.app (@legal_ieval_const q81.obj q38.obj q82 q81) (plot_id q81) :); have q86 := (Plot.app
                                                                                          (@legal_ieval_const q38.obj q34.obj q39 q81) q85 :); have q87 := (Plot.app (@legal_ieval_const q34.obj q29.obj q35 q81) q86 :); have q88 := (Plot.app
                                                                                          (@legal_ieval_const q29.obj q25.obj q30 q81) q87 :); have q89 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q81) q88 :); have q90 := (Plot.app
                                                                                          (@legal_ieval_const q21.obj q14.obj q22 q81) q89 :); have q93 := (fun (q91 : NSA.Obj.El q81.obj) => @ival._proof_1 q17 (HFinset.pred (q23 (ieval q26
                                                                                          (ieval q30 (ieval q35 (ieval q39 (ieval q82 q91)))))).points) (ifst (q83 q91)) :); have q96 := (fun (q94 : NSA.Obj.El q81.obj) =>
                                                                                          @HFinset.pred._proof_1 q17 ((q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39 (ieval q82 q94)))))).points) :); have q97 := (Plot.app
                                                                                          (@Grain.legal_points G q81) (Plot.app (Plot.asLegal q24 q81) q89) :); have q98 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2)
                                                                                          (@legal_auto _ _ _ q52 q53 q81) q97 :); have q99 := (@Transfer.Prog.plot_push _ _ q59 _ _ (fun i => HFinset.pred (q23 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q39 (ieval q82 i)))))).points) (@legal_auto _ _ _ q52 q53 q81) (@Transfer.Prog.plot_read _ _ _ _ _ _ q96 q98) :); have q102 := (fun
                                                                                          (q100 : NSA.Obj.El q81.obj) => @ifst._proof_1 (Grain.index (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39 (ieval q82 q100))))))) (Grain.index (q27
                                                                                          (ieval q30 (ieval q35 (ieval q39 (ieval q82 q100)))))) (q83 q100) :); have q103 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                                          (Option Unit))) Transfer.Prog.empty q81 :); have q104 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (q23 (ieval q26
                                                                                          (ieval q30 (ieval q35 (ieval q39 (ieval q82 i))))))) q103 (@Transfer.Prog.plot_readType q81 _ q61 _ q99) :); have q107 := (fun
                                                                                          (q105 : NSA.Obj.El q81.obj) => @HFinset.pred._proof_1 q17 ((q27 (ieval q30 (ieval q35 (ieval q39 (ieval q82 q105))))).points) :);
                                                                                          have q108 := (Plot.app (@Grain.legal_points G q81) (Plot.app (Plot.asLegal q28 q81) q88) :); have q109 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                          Finset ρ.2) (@legal_auto _ _ _ q52 q53 q81) q108 :); have q110 := (@Transfer.Prog.plot_push _ _ q59 _ _ (fun i => HFinset.pred (q27 (ieval q30
                                                                                          (ieval q35 (ieval q39 (ieval q82 i))))).points) (@legal_auto _ _ _ q52 q53 q81) (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q109) :);
                                                                                          have q111 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => Grain.index (q27 (ieval q30 (ieval q35 (ieval q39 (ieval q82 i)))))) q104
                                                                                          (Transfer.Prog.plot_readType _ q61 q110) :); have q112 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q102 (Transfer.Prog.plot_push _ q70 q111 q84) :);
                                                                                          have q113 := (@Transfer.Prog.plot_push _ _ q61 (fun i => ISub (HFinset.pred (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39
                                                                                          (ieval q82 i)))))).points)) _ (fun i => ifst (q83 i)) q99 q112 :); have q114 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.asLegal q18 q81) q90)
                                                                                          (fun i => x (q83 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q93 q113) :); have q117 := (fun (q115 : NSA.Obj.El q81.obj) => @ival._proof_1 q17
                                                                                          (HFinset.pred (q27 (ieval q30 (ieval q35 (ieval q39 (ieval q82 q115))))).points) (isnd (q83 q115)) :); have q120 := (fun
                                                                                          (q118 : NSA.Obj.El q81.obj) => @isnd._proof_1 (Grain.index (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39 (ieval q82 q118))))))) (Grain.index (q27
                                                                                          (ieval q30 (ieval q35 (ieval q39 (ieval q82 q118)))))) (q83 q118) :); have q121 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q120
                                                                                          (Transfer.Prog.plot_push _ q70 q111 q84) :); have q122 := (@Transfer.Prog.plot_push _ _ q61 (fun i => ISub (HFinset.pred (q27 (ieval q30 (ieval q35
                                                                                          (ieval q39 (ieval q82 i))))).points)) _ (fun i => isnd (q83 i)) q110 q121 :); (@Plot.app _ _ _ _ _ _ _ _ q114 (fun i => y (q83 i))
                                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q117 q122) :) :); let q125 := (fun i => NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39 i)))))
                                                                                          (q27 (ieval q30 (ieval q35 (ieval q39 i))))) :); have q126 := (@plot_fun q38 q125 (fun i x => NSA.Obj.El q17) q19 q19 (fun i =>
                                                                                          instLawElInternalSpaceDyn (grid (q23 (ieval q26 (ieval q30 (ieval q35 (ieval q39 i))))) (q27 (ieval q30 (ieval q35 (ieval q39 i)))))) (fun i x =>
                                                                                          instLawElInternalSpaceDyn q17) (fun i p => q16 (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q39 i))))) (x p) (y p)) q124 :); have q145 := (fun
                                                                                          (q127 : Probe) (q128 : NSA.Obj.El (Arr q127.obj q38.obj)) (q129 : (j : NSA.Obj.El q127.obj) → NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q39 (ieval q128 j)))))) (q27 (ieval q30 (ieval q35 (ieval q39 (ieval q128 j))))))) (q130 : Plot q129) => have q131 := (Plot.app
                                                                                          (@legal_ieval_const q127.obj q38.obj q128 q127) (plot_id q127) :); have q132 := (Plot.app (@legal_ieval_const q38.obj q34.obj q39 q127) q131 :);
                                                                                          have q133 := (Plot.app (@legal_ieval_const q34.obj q29.obj q35 q127) q132 :); have q134 := (Plot.app
                                                                                          (@legal_ieval_const q29.obj q25.obj q30 q127) q133 :); have q135 := (Plot.app (@legal_ieval_const q25.obj q21.obj q26 q127) q134 :);
                                                                                          have q136 := (Plot.app (@legal_ieval_const q21.obj q14.obj q22 q127) q135 :); have q137 := (Plot.app
                                                                                          (@legal_ieval_const q14.obj q10.obj q15 q127) q136 :); have q138 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q127) q137 :);
                                                                                          have q139 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q127) q138 :); have q140 := (Plot.app (@legal_lo G κ C q127) (Plot.app
                                                                                          (Plot.asLegal q5 q127) q139) :); have q141 := (Plot.app q140 (Plot.app (Plot.asLegal q24 q127) q135) :); have q142 := (Plot.app q141 (Plot.app
                                                                                          (Plot.asLegal q28 q127) q134) :); have q143 := (Plot.app q142 (Plot.app (Plot.asLegal q9 q127) q138) :); have q144 := (Plot.app q143 (Plot.app
                                                                                          (Plot.asLegal q13 q127) q137) :); (Plot.app q144 q130 :) :); have q146 := (@plot_fun q38 q125 (fun i x => Obj.Sub (q4 (ieval q7 (ieval q11 (ieval q15
                                                                                          (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q39 i)))))))))) q19 C.zoneSpace (fun i => instLawElInternalSpaceDyn (grid (q23 (ieval q26
                                                                                          (ieval q30 (ieval q35 (ieval q39 i))))) (q27 (ieval q30 (ieval q35 (ieval q39 i)))))) (fun i x => Sub.instLawZoneSpace) (fun i p => lo (q8 (ieval q11
                                                                                          (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q39 i)))))))) (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q39 i))))))) p) q145 :); have q151 := (fun (q147 : NSA.Obj.El q38.obj) => fun (q148 : NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35
                                                                                          (ieval q39 q147))))) (q27 (ieval q30 (ieval q35 (ieval q39 q147)))))) => CanCombine.mod (q31 (ieval q35 (ieval q39 q147))) (@x_mod G _ _ q148)
                                                                                          (@y_mod G _ _ q148) :); have q152 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q80 q126) q146) q151 (@plot_proof q38 _ q151) :);
                                                                                          have q154 := (fun (q153 : NSA.Obj.El q38.obj) => join_lo (q36 (ieval q39 q153)) (q40 q153) :); have q155 := (@Plot.app _ _ _ _ _ _ _ _ q152 q154
                                                                                          (@plot_proof q38 _ q154) :); have q192 : (∀ (q156 : NSA.Obj.El q38.obj) (q157 : Probe), Plot fun (i : NSA.Obj.El q157.obj) (p : NSA.Obj.El (grid (q23
                                                                                                                         (ieval q26 (ieval q30 (ieval q35 (ieval q39 q156))))) (q27 (ieval q30 (ieval q35 (ieval q39 q156)))))) => q16
                                                                                                                         (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q39 q156))))) (x p) (y p)) := (fun (q156 : NSA.Obj.El q38.obj) =>
                                                                                          let q161 := (ieval q30 (ieval q35 (ieval q39 q156)) :); let q162 := (q23 (ieval q26 q161) :); let q163 := (q27 q161 :);
                                                                                          let q164 := (grid q162 q163 :); let q168 := (HFinset.pred q162.points :); let q169 := (Grain.index q162 :); let q170 := (Grain.index q163 :);
                                                                                          let q181 := (HFinset.pred q163.points :); (fun (q157 : Probe) => have q189 := (fun (q158 : Probe) (q159 : NSA.Obj.El (Arr q158.obj q157.obj))
                                                                                          (q160 : NSA.Obj.El q158.obj → NSA.Obj.El q164) (q165 : Plot q160) => have q166 := (CanCombine.legal (q31 (ieval q35 (ieval q39 q156))) q158 :);
                                                                                          have q171 := (fun (q167 : NSA.Obj.El q158.obj) => @ival._proof_1 q17 q168 (ifst (q160 q167)) :); have q172 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                          (fixed (Option (Sigma q59)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q59 (IPred q17) q53 q168) q158 :); have q174 := (fun
                                                                                          (q173 : NSA.Obj.El q158.obj) => @ifst._proof_1 q169 q170 (q160 q173) :); have q176 := (@legal_auto _ _ _ q175 (Transfer.Prog.push
                                                                                          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                          (GermKit.U.standard Type) Transfer.Prog.empty q169) q170) q158 :); have q177 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q174
                                                                                          (Transfer.Prog.plot_push _ q70 q176 q165) :); have q178 := (@Transfer.Prog.plot_push _ _ q61 (fun i => ISub q168) _ (fun i => ifst
                                                                                          (q160 i)) q172 q177 :); have q179 := (@Plot.app _ _ _ _ _ _ _ _ q166 (fun i => x (q160 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q171 q178) :);
                                                                                          have q182 := (fun (q180 : NSA.Obj.El q158.obj) => @ival._proof_1 q17 q181 (isnd (q160 q180)) :); have q183 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                          (fixed (Option (Sigma q59)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q59 (IPred q17) q53 q181) q158 :); have q185 := (fun
                                                                                          (q184 : NSA.Obj.El q158.obj) => @isnd._proof_1 q169 q170 (q160 q184) :); have q186 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q185
                                                                                          (Transfer.Prog.plot_push _ q70 q176 q165) :); have q187 := (@Transfer.Prog.plot_push _ _ q61 (fun i => ISub q181) _ (fun i => isnd
                                                                                          (q160 i)) q183 q186 :); (@Plot.app _ _ _ _ _ _ _ _ q179 (fun i => y (q160 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q182 q187) :) :); (@plot_fun q157
                                                                                          (fun i => NSA.Obj.El q164) (fun i x => NSA.Obj.El q17) q19 q19 (fun i => instLawElInternalSpaceDyn q164) (fun i x => instLawElInternalSpaceDyn q17)
                                                                                          (fun i p => q16 (ieval q22 (ieval q26 q161)) (x p) (y p)) q189 :) :) :); have q193 := (@Plot.app _ _ _ _ _ _ _ _ q155 q192
                                                                                          (@plot_proof q38 _ q192) :); have q218 : (∀ (q194 : NSA.Obj.El q38.obj) (q195 : Probe), Plot fun (i : NSA.Obj.El q195.obj) (p : NSA.Obj.El (grid (q23
                                                                                                                         (ieval q26 (ieval q30 (ieval q35 (ieval q39 q194))))) (q27 (ieval q30 (ieval q35 (ieval q39 q194)))))) => lo (q8
                                                                                                                         (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 (ieval q39 q194)))))))) (q12 (ieval q15 (ieval q22
                                                                                                                         (ieval q26 (ieval q30 (ieval q35 (ieval q39 q194))))))) p) := (fun (q194 : NSA.Obj.El q38.obj) =>
                                                                                          let q199 := (ieval q30 (ieval q35 (ieval q39 q194)) :); let q200 := (ieval q26 q199 :); let q201 := (grid (q23 q200) (q27 q199) :);
                                                                                          let q203 := (ieval q15 (ieval q22 q200) :); let q204 := (ieval q11 q203 :); let q205 := (q4 (ieval q7 q204) :); let q210 := (q8 q204 :);
                                                                                          let q212 := (q12 q203 :); (fun (q195 : Probe) => have q215 := (fun (q196 : Probe) (q197 : NSA.Obj.El (Arr q196.obj q195.obj))
                                                                                          (q198 : NSA.Obj.El q196.obj → NSA.Obj.El q201) (q202 : Plot q198) => have q206 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q205 q196 :);
                                                                                          have q207 := (@legal_auto _ _ _ (@Grain.instAllLegal G) (q23 q200) q196 :); have q208 := (Plot.app (Plot.app (@legal_lo G κ C q196) q206) q207 :);
                                                                                          have q209 := (@legal_auto _ _ _ (@Grain.instAllLegal G) (q27 q199) q196 :); have q211 := (@legal_auto _ _ _ (@instAllLegal G κ C q205) q210 q196 :);
                                                                                          have q213 := (@legal_auto _ _ _ (@instAllLegal G κ C q205) q212 q196 :); have q214 := (Plot.app (Plot.app (Plot.app q208 q209) q211) q213 :);
                                                                                          (Plot.app q214 q202 :) :); (@plot_fun q195 (fun i => NSA.Obj.El q201) (fun i x => Obj.Sub q205) q19 C.zoneSpace (fun i =>
                                                                                          instLawElInternalSpaceDyn q201) (fun i x => Sub.instLawZoneSpace) (fun i p => lo q210 q212 p) q215 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q193 q218
                                                                                          (@plot_proof q38 _ q218) :) :); have q298 := (fun (q297 : NSA.Obj.El q34.obj) => CanCombine.legal (q31 (ieval q35 q297)) :); have q302 := (fun
                                                                                          (q299 : NSA.Obj.El q34.obj) => have q300 := (@Grain.instSmallIndex G (q23 (ieval q26 (ieval q30 (ieval q35 q299)))) :);
                                                                                          have q301 := (@Grain.instSmallIndex G (q27 (ieval q30 (ieval q35 q299))) :); (@Scale.instSmallProdObj _ _ _ q300 q301 :) :); have q305 := (fun
                                                                                          (q303 : NSA.Obj.El q34.obj) => @instNonemptyElGrid G (q23 (ieval q26 (ieval q30 (ieval q35 q303)))) (q27 (ieval q30 (ieval q35 q303))) :);
                                                                                          have q311 := (fun (q306 : NSA.Obj.El q34.obj) => fun (q307 : NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35 q306)))) (q27 (ieval q30
                                                                                          (ieval q35 q306))))) => have q308 := (@x_mod G (q23 (ieval q26 (ieval q30 (ieval q35 q306)))) (q27 (ieval q30 (ieval q35 q306))) q307 :);
                                                                                          have q309 := (@y_mod G (q23 (ieval q26 (ieval q30 (ieval q35 q306)))) (q27 (ieval q30 (ieval q35 q306))) q307 :); (CanCombine.mod (q31
                                                                                          (ieval q35 q306)) q308 q309 :) :); have q314 := (fun (q312 : NSA.Obj.El q34.obj) (q313 : On (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30
                                                                                          (ieval q35 q312)))))) (q27 (ieval q30 (ieval q35 q312)))) => join_lo (q36 q312) q313 :); have q346 := (fun (q315 : NSA.Obj.El q34.obj) (q316 : Legal
                                                                                          (q16 (ieval q22 (ieval q26 (ieval q30 (ieval q35 q315)))))) => fun (q317 : Probe) => have q343 := (fun (q318 : Probe) (q319 : NSA.Obj.El
                                                                                          (Arr q318.obj q317.obj)) (q320 : NSA.Obj.El q318.obj → NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35 q315)))) (q27 (ieval q30
                                                                                          (ieval q35 q315))))) (q321 : Plot q320) => have q324 := (fun (q322 : NSA.Obj.El q318.obj) => @ival._proof_1 q17 (HFinset.pred (q23 (ieval q26
                                                                                          (ieval q30 (ieval q35 q315)))).points) (ifst (q320 q322)) :); have q325 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q59))))
                                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q59 (IPred q17) q53 (HFinset.pred (q23 (ieval q26 (ieval q30 (ieval q35 q315)))).points)) q318 :);
                                                                                          have q328 := (fun (q326 : NSA.Obj.El q318.obj) => @ifst._proof_1 (Grain.index (q23 (ieval q26 (ieval q30 (ieval q35 q315))))) (Grain.index (q27
                                                                                          (ieval q30 (ieval q35 q315)))) (q320 q326) :); have q329 := (@legal_auto _ _ _ q175 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                                          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Grain.index (q23 (ieval q26
                                                                                          (ieval q30 (ieval q35 q315)))))) (Grain.index (q27 (ieval q30 (ieval q35 q315))))) q318 :); have q330 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q328
                                                                                          (Transfer.Prog.plot_push _ q70 q329 q321) :); have q331 := (@Transfer.Prog.plot_push _ _ q61 (fun i => ISub (HFinset.pred (q23 (ieval q26 (ieval q30
                                                                                          (ieval q35 q315)))).points)) _ (fun i => ifst (q320 i)) q325 q330 :); have q332 := (@Plot.app _ _ _ _ _ _ _ _ (q316 q318) (fun i => x (q320 i))
                                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q324 q331) :); have q335 := (fun (q333 : NSA.Obj.El q318.obj) => @ival._proof_1 q17 (HFinset.pred (q27
                                                                                          (ieval q30 (ieval q35 q315))).points) (isnd (q320 q333)) :); have q336 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q59))))
                                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q59 (IPred q17) q53 (HFinset.pred (q27 (ieval q30 (ieval q35 q315))).points)) q318 :); have q339 := (fun
                                                                                          (q337 : NSA.Obj.El q318.obj) => @isnd._proof_1 (Grain.index (q23 (ieval q26 (ieval q30 (ieval q35 q315))))) (Grain.index (q27 (ieval q30
                                                                                          (ieval q35 q315)))) (q320 q337) :); have q340 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q339 (Transfer.Prog.plot_push _ q70 q329 q321) :);
                                                                                          have q341 := (@Transfer.Prog.plot_push _ _ q61 (fun i => ISub (HFinset.pred (q27 (ieval q30 (ieval q35 q315))).points)) _ (fun i => isnd
                                                                                          (q320 i)) q336 q340 :); (@Plot.app _ _ _ _ _ _ _ _ q332 (fun i => y (q320 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q335 q341) :) :); (@plot_fun q317
                                                                                          (fun i => NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35 q315)))) (q27 (ieval q30 (ieval q35 q315))))) (fun i x => NSA.Obj.El q17) q19 q19
                                                                                          (fun i => instLawElInternalSpaceDyn (grid (q23 (ieval q26 (ieval q30 (ieval q35 q315)))) (q27 (ieval q30 (ieval q35 q315))))) (fun i x =>
                                                                                          instLawElInternalSpaceDyn q17) (fun i p => q16 (ieval q22 (ieval q26 (ieval q30 (ieval q35 q315)))) (x p) (y p)) q343 :) :); have q363 := (fun
                                                                                          (q347 : NSA.Obj.El q34.obj) => fun (q348 : Probe) => have q360 := (fun (q349 : Probe) (q350 : NSA.Obj.El (Arr q349.obj q348.obj))
                                                                                          (q351 : NSA.Obj.El q349.obj → NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35 q347)))) (q27 (ieval q30 (ieval q35 q347)))))
                                                                                          (q352 : Plot q351) => have q353 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30
                                                                                          (ieval q35 q347)))))))) q349 :); have q354 := (@legal_auto _ _ _ (@Grain.instAllLegal G) (q23 (ieval q26 (ieval q30 (ieval q35 q347)))) q349 :);
                                                                                          have q355 := (Plot.app (Plot.app (@legal_lo G κ C q349) q353) q354 :); have q356 := (@legal_auto _ _ _ (@Grain.instAllLegal G) (q27 (ieval q30
                                                                                          (ieval q35 q347))) q349 :); have q357 := (@legal_auto _ _ _ (@instAllLegal G κ C _) (q8 (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30
                                                                                          (ieval q35 q347))))))) q349 :); have q358 := (@legal_auto _ _ _ (@instAllLegal G κ C _) (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30
                                                                                          (ieval q35 q347)))))) q349 :); have q359 := (Plot.app (Plot.app (Plot.app q355 q356) q357) q358 :); (Plot.app q359 q352 :) :); (@plot_fun q348
                                                                                          (fun i => NSA.Obj.El (grid (q23 (ieval q26 (ieval q30 (ieval q35 q347)))) (q27 (ieval q30 (ieval q35 q347))))) (fun i x => Obj.Sub (q4 (ieval q7
                                                                                          (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 q347))))))))) q19 C.zoneSpace (fun i => instLawElInternalSpaceDyn (grid (q23
                                                                                          (ieval q26 (ieval q30 (ieval q35 q347)))) (q27 (ieval q30 (ieval q35 q347))))) (fun i x => Sub.instLawZoneSpace) (fun i p => lo (q8 (ieval q11
                                                                                          (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 q347))))))) (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30
                                                                                          (ieval q35 q347)))))) p) q360 :) :); (@plot_fun q34 (fun i => On (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 i)))))) (q27 (ieval q30
                                                                                          (ieval q35 i)))) (fun i x => Flag (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 i))))))))) q33 (space C) (fun i =>
                                                                                          instLawTrivialSpaceUnit (On (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 i)))))) (q27 (ieval q30 (ieval q35 i))))) (fun i x =>
                                                                                          instLawSpace) (fun i hy => have this := q298 i; span (fun p => q16 (ieval q22 (ieval q26 (ieval q30 (ieval q35 i)))) (x p) (y p)) (fun p => lo (q8
                                                                                          (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 i))))))) (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 (ieval q35 i)))))) p)
                                                                                          (q311 i) (q314 i hy) (q346 i this) (q363 i)) q296 :) :); (@plot_fun q29 (fun i => On (q8 (ieval q11 (ieval q15 (ieval q22 (ieval q26
                                                                                          (ieval q30 i)))))) (q23 (ieval q26 (ieval q30 i)))) (fun i x => On (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 i))))) (q27 (ieval q30 i)) → Flag
                                                                                          (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30 i)))))))) q33 (Space.hom q33 (space C)) (fun i => instLawTrivialSpaceUnit (On (q8
                                                                                          (ieval q11 (ieval q15 (ieval q22 (ieval q26 (ieval q30 i)))))) (q23 (ieval q26 (ieval q30 i))))) (fun i x => instLawForallHom) (fun i hx hy =>
                                                                                          have this := q366 (q31 i); span (fun p => q16 (ieval q22 (ieval q26 (ieval q30 i))) (x p) (y p)) (fun p => lo (q8 (ieval q11 (ieval q15 (ieval q22
                                                                                          (ieval q26 (ieval q30 i)))))) (q12 (ieval q15 (ieval q22 (ieval q26 (ieval q30 i))))) p) (q378 (q31 i)) (q379 hx hy) (q413 this) q434) q365 :) :);
                                                                                          (@plot_fun q25 (fun i => CanCombine G (q16 (ieval q22 (ieval q26 i)))) (fun i x => On (q8 (ieval q11 (ieval q15 (ieval q22 (ieval q26 i))))) (q23
                                                                                          (ieval q26 i)) → On (q12 (ieval q15 (ieval q22 (ieval q26 i)))) (q27 i) → Flag (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q22
                                                                                          (ieval q26 i))))))) q33 q437 (fun i => instLawTrivialSpaceUnit (CanCombine G (q16 (ieval q22 (ieval q26 i))))) (fun i x => instLawForallHom)
                                                                                          (fun i h hx hy => have this := q366 h; span (fun p => q16 (ieval q22 (ieval q26 i)) (x p) (y p)) (fun p => lo (q8 (ieval q11 (ieval q15 (ieval q22
                                                                                          (ieval q26 i))))) (q12 (ieval q15 (ieval q22 (ieval q26 i)))) p) (q378 h) (q379 hx hy) (q413 this) q434) q436 :) :); (@plot_fun q21 (fun i => Grain G)
                                                                                          (fun i x => CanCombine G (q16 (ieval q22 i)) → On (q8 (ieval q11 (ieval q15 (ieval q22 i)))) (q23 i) → On (q12 (ieval q15 (ieval q22 i))) x → Flag (q4
                                                                                          (ieval q7 (ieval q11 (ieval q15 (ieval q22 i)))))) q19 q440 (fun i => Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom)
                                                                                          (fun i {r} h hx hy => have this := q366 h; span (fun p => q16 (ieval q22 i) (x p) (y p)) (fun p => lo (q8 (ieval q11 (ieval q15 (ieval q22 i)))) (q12
                                                                                          (ieval q15 (ieval q22 i))) p) (q378 h) (q379 hx hy) (q413 this) q434) q439 :) :); (@plot_fun q14 (fun i => Grain G) (fun i x =>
                                                                                          {r : Grain G} → CanCombine G (q16 i) → On (q8 (ieval q11 (ieval q15 i))) x → On (q12 (ieval q15 i)) r → Flag (q4 (ieval q7 (ieval q11
                                                                                          (ieval q15 i))))) q19 q443 (fun i => Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {s r} h hx hy => have this := q366 h; span
                                                                                          (fun p => q16 i (x p) (y p)) (fun p => lo (q8 (ieval q11 (ieval q15 i))) (q12 (ieval q15 i)) p) (q378 h) (q379 hx hy) (q413 this) q434) q442 :) :);
                                                                                          (@plot_fun q10 (fun i => NSA.Obj.El q17 → NSA.Obj.El q17 → NSA.Obj.El q17) (fun i x => {s r : Grain G} → CanCombine G x → On (q8 (ieval q11 i)) s → On
                                                                                          (q12 i) r → Flag (q4 (ieval q7 (ieval q11 i)))) q20 q446 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i {f} {s r} h hx hy =>
                                                                                          have this := q366 h; span (fun p => f (x p) (y p)) (fun p => lo (q8 (ieval q11 i)) (q12 i) p) (q378 h) (q379 hx hy) (q413 this) q434) q445 :) :);
                                                                                          (@plot_fun q6 (fun i => Flag (q4 (ieval q7 i))) (fun i x =>
                                                                                          {f : NSA.Obj.El q17 → NSA.Obj.El q17 → NSA.Obj.El q17} → {s r : Grain G} → CanCombine G f → On (q8 i) s → On x r → Flag (q4 (ieval q7 i)))
                                                                                          (space C) q449 (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i {Y} {f} {s r} h hx hy => have this := q366 h; span (fun p => f (x p)
                                                                                          (y p)) (fun p => lo (q8 i) Y p) (q378 h) (q379 hx hy) (q413 this) q434) q448 :) :); (@plot_fun q2 (fun i => Flag (q4 i)) (fun i x =>
                                                                                          {Y : Flag (q4 i)} → {f : NSA.Obj.El q17 → NSA.Obj.El q17 → NSA.Obj.El q17} → {s r : Grain G} → CanCombine G f → On x s → On Y r → Flag (q4 i))
                                                                                          (space C) q452 (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i {X Y} {f} {s r} h hx hy => have this := q366 h; span (fun p => f (x p)
                                                                                          (y p)) (fun p => lo X Y p) (q378 h) (q379 hx hy) (q413 this) q434) q451 :) :);
                                                                                          (@plot_fun q1 (fun i => HX.Obj C) (fun i x =>
                                                                                             {X Y : Flag x} → {f : NSA.Obj.El q17 → NSA.Obj.El q17 → NSA.Obj.El q17} → {s r : Grain G} → CanCombine G f → On X s → On Y r → Flag x)
                                                                                             (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom (space C) q452) (fun i =>
                                                                                             instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} {X Y} {f} {s r} h hx hy => have this := q366 h; span (fun p => f
                                                                                             (x p) (y p)) (fun p => lo X Y p) (q378 h) (q379 hx hy) (q413 this) q434) q454 :))

theorem combineVia_spec (h : CanCombine G f) (hx : X.On s) (hy : Y.On r) {t u} :
    (combineVia h hx hy).cut t ≤ u ↔
      ∀ a b, t ≤ f a b → X.cut a ⊓ Y.cut b ≤ u := by
  rw [combineVia,cut_span_le]
  refine ⟨?_, fun k p e => k _ _ e⟩
  intro k a b ht
  rcases lt_or_ge s.hi a with h₁|h₁
  · simp [hx.high h₁]
  rcases lt_or_ge r.hi b with h₂|h₂
  · simp [hy.high h₂]
  rw [← hx.ceil h₁, ← hy.ceil h₂]
  obtain ⟨p,e,g⟩ := exists_xy (Grain.ceil_mem h₁) (Grain.ceil_mem h₂)
  rw [← e, ← g]
  apply k p
  rw [e,g]
  exact ht.trans (h.mono (Grain.le_ceil h₁) (Grain.le_ceil h₂))

/-- Apply a monotone binary function to two scores. -/
def combine (X Y : V.Flag) (f : ℝˢ → ℝˢ → ℝˢ) (h : CanCombine G f) : V.Flag :=
  combineVia h X.grain.choose_spec Y.grain.choose_spec

theorem cut_combine_le {h t u} :
    (X.combine Y f h).cut t ≤ u ↔ ∀ a b, t ≤ f a b → X.cut a ⊓ Y.cut b ≤ u :=
  combineVia_spec ..

theorem le_cut_combine {a b t} {h} (ht : t ≤ f a b) :
    X.cut a ⊓ Y.cut b ≤ (X.combine Y f h).cut t :=
  cut_combine_le.mp le_rfl a b ht

theorem combine_le {h} {Z : V.Flag} :
    X.combine Y f h ≤ Z ↔ ∀ a b, X.cut a ⊓ Y.cut b ≤ Z.cut (f a b) :=
  ⟨fun k a b => cut_combine_le.mp (k _) a b le_rfl,
   fun k _ => cut_combine_le.mpr fun a b ht => (k a b).trans (Z.antitone ht)⟩

theorem combine_eq (h : CanCombine G f) (hx : X.On s) (hy : Y.On r) :
    X.combine Y f h = combineVia h hx hy :=
  ext fun _ => eq_of_forall_ge_iff fun _ => by rw [cut_combine_le,combineVia_spec]

theorem legal_combine : Legal (@combine G κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Flag (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → Flag (x i)), Plot x_2 → ∀ (x_3 : NSA.Obj.El ↑I → NSA.Obj.El (fixed ℝ) → NSA.Obj.El
    (fixed ℝ) → NSA.Obj.El (fixed ℝ)), Plot x_3 → ∀ (x_4 : ∀ (i : NSA.Obj.El ↑I), CanCombine G (x_3 i)), Plot x_4 → Plot fun i => combine (x_1 i) (x_2 i) (x_3 i) (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 =>
    plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex a r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a_2 r_2) r_3)
    (fun j => x_3 (ieval r_3 j)) (Plot.reindex a_3 r_3) x_4 a_4
  refine fun I v hv p hp q hq op ho h hh => (?_ : Plot fun i => combine (p i) (q i) (op i) (h i))
  obtain ⟨_,_,a⟩ := grains hp.asLegal
  obtain ⟨_,_,b⟩ := grains hq.asLegal
  rw [funext fun i => combine_eq (h i) (a i) (b i)]
  rename_i p4_1 p4_2 p4_3 p4_4
  exact Plot.app
          (Plot.app
            (Plot.app
              (Plot.app
                (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_combineVia I) hv) hp) hq) ho)
                  (Plot.app (‹Legal p4_1› I) (plot_id I)))
                (Plot.app (‹Legal p4_3› I) (plot_id I)))
              (plot_proof fun i => h i))
            (plot_proof fun i => a i))
          (plot_proof fun i => b i)

theorem On.combine (hx : X.On s) (hy : Y.On r) {g : Grain G}
    (w : ∀ a ∈ s, ∀ b ∈ r, f a b ∈ g) {h} :
    (X.combine Y f h).On g := by
  rw [combine_eq h hx hy]; simp only [combineVia]
  exact span_on fun p => w _ (x_mem p) _ (y_mem p)

theorem Within.combine {a b c d} (hx : X.Within a b) (hy : Y.Within c d)
    {h : CanCombine G f} :
    (X.combine Y f h).Within (f a c) (f b d) where
  low k := top_unique (le_trans (by rw [hx.low le_rfl,hy.low le_rfl,inf_idem])
    (le_cut_combine k))
  high k := by
    rw [eq_bot_iff,cut_combine_le]
    intro i j e
    rcases lt_or_ge b i with x | x
    · simp [hx.high x]
    rcases lt_or_ge d j with y | y
    · simp [hy.high y]
    exact (not_le.mpr k (e.trans (h.mono x y))).elim

theorem combine_mono {X' Y' : V.Flag} (hx : X ≤ X') (hy : Y ≤ Y') {h} :
    X.combine Y f h ≤ X'.combine Y' f h :=
  combine_le.mpr fun a b => (inf_le_inf (hx a) (hy b)).trans (le_cut_combine le_rfl)

/-! ## Unary -/

def rescore (X : V.Flag) (f : ℝˢ → ℝˢ) (m : Monotone f)
    (b : ∀ ⦃x⦄, G.Mod x → G.Mod (f x)) (l : Legal f) : V.Flag :=
  X.combine X (fun x _ => f x) ⟨fun h _ => m h, fun h _ => b h, by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (l J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))⟩

set_option maxRecDepth 100000 in
theorem legal_rescore : Legal (@rescore G κ C) := by unfold rescore; (set_option backward.isDefEq.respectTransparency false in
                                                                               let q13 := fixed ℝ
                                                                               let q15 := internalSpace Dyn
                                                                               let q16 := Space.hom q15 q15
                                                                               let q21 := trivialSpace Unit
                                                                               let q55 := fun (x : NSA.Obj.El q13) => NSA.Obj.El q13 → NSA.Obj.El q13
                                                                               have q121 := fun (q89 : NSA.Obj.El q13 → NSA.Obj.El q13) (q90 : Monotone q89) (q91 : ∀ ⦃x : NSA.Obj.El q13⦄, Scale.Mod G x → Scale.Mod G (q89 x))
                                                                                 (q92 : Legal q89) => have q99 := (fun {q93 : NSA.Obj.El q13} {q94 : NSA.Obj.El q13} {q95 : NSA.Obj.El q13} {q96 : NSA.Obj.El q13} (q97 : q93 ≤ q95)
                                                                                 (q98 : q94 ≤ q96) => @q90 _ _ q97 :); have q104 := (fun {q100 : NSA.Obj.El q13} {q101 : NSA.Obj.El q13} (q102 : Scale.Mod G q100) (q103 : Scale.Mod G q101) =>
                                                                                 @q91 _ q102 :); have q120 := (fun (q105 : Probe) => have q118 := (fun (q106 : Probe) (q107 : NSA.Obj.El (Arr q106.obj q105.obj))
                                                                                 (q108 : NSA.Obj.El q106.obj → NSA.Obj.El q13) (q109 : Plot q108) => have q116 := (fun (q110 : Probe) (q111 : NSA.Obj.El (Arr q110.obj q106.obj))
                                                                                 (q112 : NSA.Obj.El q110.obj → NSA.Obj.El q13) (q113 : Plot q112) => have q114 := (Plot.app (@legal_ieval_const q110.obj q106.obj q111 q110) (plot_id q110) :);
                                                                                 (Plot.app (q92 q110) (Plot.app (Plot.asLegal q109 q110) q114) :) :); (@plot_fun q106 (fun i => NSA.Obj.El q13) (fun i x => NSA.Obj.El q13) q15 q15 (fun i =>
                                                                                 instLawElInternalSpaceDyn q13) (fun i x => instLawElInternalSpaceDyn q13) (fun i x => q89 (q108 i)) q116 :) :); (@plot_fun q105 (fun i => NSA.Obj.El q13)
                                                                                 (fun i => q55) q15 q16 (fun i => instLawElInternalSpaceDyn q13) (fun i x => instLawForallHom) (fun i x x_1 => q89 x) q118 :) :);
                                                                                 (CanCombine.mk @q99 @q104 q120 :)
                                                                               let q126 := Space.hom q21 (Space.hom q21 (space C))
                                                                               let q129 := Space.hom q21 q126
                                                                               let q132 := Space.hom q16 q129
                                                                               exact fun (q1 : Probe) => have q134 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                 have q131 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Flag (q4 (ieval q7 j))) (q9 : Plot q8) =>
                                                                                 have q128 := (fun (q10 : Probe) (q11 : NSA.Obj.El (Arr q10.obj q6.obj)) (q12 : NSA.Obj.El q10.obj → NSA.Obj.El q13 → NSA.Obj.El q13) (q14 : Plot q12) =>
                                                                                 have q125 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q10.obj)) (q19 : ∀ (j : NSA.Obj.El q17.obj), Monotone (q12 (ieval q18 j))) (q20 : Plot q19) =>
                                                                                 have q123 := (fun (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q17.obj)) (q24 : ∀ (j : NSA.Obj.El q22.obj) ⦃x : NSA.Obj.El q13⦄, Scale.Mod G x → Scale.Mod G
                                                                                 (q12 (ieval q18 (ieval q23 j)) x)) (q25 : Plot q24) => have q88 := (fun (q26 : Probe) (q27 : NSA.Obj.El (Arr q26.obj q22.obj))
                                                                                 (q28 : ∀ (j : NSA.Obj.El q26.obj), Legal (q12 (ieval q18 (ieval q23 (ieval q27 j))))) (q29 : Plot q28) => have q30 := (Plot.app
                                                                                 (@legal_ieval_const q26.obj q22.obj q27 q26) (plot_id q26) :); have q31 := (Plot.app (@legal_ieval_const q22.obj q17.obj q23 q26) q30 :); have q32 := (Plot.app
                                                                                 (@legal_ieval_const q17.obj q10.obj q18 q26) q31 :); have q33 := (Plot.app (@legal_ieval_const q10.obj q6.obj q11 q26) q32 :); have q34 := (Plot.app
                                                                                 (@legal_ieval_const q6.obj q2.obj q7 q26) q33 :); have q35 := (Plot.app (@legal_combine G κ C q26) (Plot.app (Plot.asLegal q5 q26) q34) :);
                                                                                 have q36 := (Plot.app q35 (Plot.app (Plot.asLegal q9 q26) q33) :); have q37 := (Plot.app q36 (Plot.app (Plot.asLegal q9 q26) q33) :); have q54 := (fun
                                                                                 (q38 : Probe) (q39 : NSA.Obj.El (Arr q38.obj q26.obj)) (q40 : NSA.Obj.El q38.obj → NSA.Obj.El q13) (q41 : Plot q40) => have q52 := (fun (q42 : Probe)
                                                                                 (q43 : NSA.Obj.El (Arr q42.obj q38.obj)) (q44 : NSA.Obj.El q42.obj → NSA.Obj.El q13) (q45 : Plot q44) => have q46 := (Plot.app
                                                                                 (@legal_ieval_const q42.obj q38.obj q43 q42) (plot_id q42) :); have q47 := (Plot.app (@legal_ieval_const q38.obj q26.obj q39 q42) q46 :); have q48 := (Plot.app
                                                                                 (@legal_ieval_const q26.obj q22.obj q27 q42) q47 :); have q49 := (Plot.app (@legal_ieval_const q22.obj q17.obj q23 q42) q48 :); have q50 := (Plot.app
                                                                                 (@legal_ieval_const q17.obj q10.obj q18 q42) q49 :); (Plot.app (Plot.app (Plot.asLegal q14 q42) q50) (Plot.app (Plot.asLegal q41 q42) q46) :) :);
                                                                                 (@plot_fun q38 (fun i => NSA.Obj.El q13) (fun i x => NSA.Obj.El q13) q15 q15 (fun i => instLawElInternalSpaceDyn q13) (fun i x =>
                                                                                 instLawElInternalSpaceDyn q13) (fun i x => q12 (ieval q18 (ieval q23 (ieval q27 (ieval q39 i)))) (q40 i)) q52 :) :); have q56 := (@plot_fun q26 (fun i =>
                                                                                 NSA.Obj.El q13) (fun i => q55) q15 q16 (fun i => instLawElInternalSpaceDyn q13) (fun i x => instLawForallHom) (fun i x x_1 => q12 (ieval q18 (ieval q23
                                                                                 (ieval q27 i))) x) q54 :); have q86 := (fun (q57 : NSA.Obj.El q26.obj) =>
                                                                                 have q64 := (fun {q58 : NSA.Obj.El q13} {q59 : NSA.Obj.El q13} {q60 : NSA.Obj.El q13} {q61 : NSA.Obj.El q13} (q62 : q58 ≤ q60) (q63 : q59 ≤ q61) => @q19
                                                                                 (ieval q23 (ieval q27 q57)) _ _ q62 :); have q69 := (fun {q65 : NSA.Obj.El q13} {q66 : NSA.Obj.El q13} (q67 : Scale.Mod G q65) (q68 : Scale.Mod G q66) => @q24
                                                                                 (ieval q27 q57) _ q67 :); have q85 := (fun (q70 : Probe) => have q83 := (fun (q71 : Probe) (q72 : NSA.Obj.El (Arr q71.obj q70.obj))
                                                                                 (q73 : NSA.Obj.El q71.obj → NSA.Obj.El q13) (q74 : Plot q73) => have q81 := (fun (q75 : Probe) (q76 : NSA.Obj.El (Arr q75.obj q71.obj))
                                                                                 (q77 : NSA.Obj.El q75.obj → NSA.Obj.El q13) (q78 : Plot q77) => have q79 := (Plot.app (@legal_ieval_const q75.obj q71.obj q76 q75) (plot_id q75) :); (Plot.app
                                                                                 (q28 q57 q75) (Plot.app (Plot.asLegal q74 q75) q79) :) :); (@plot_fun q71 (fun i => NSA.Obj.El q13) (fun i x => NSA.Obj.El q13) q15 q15 (fun i =>
                                                                                 instLawElInternalSpaceDyn q13) (fun i x => instLawElInternalSpaceDyn q13) (fun i x => q12 (ieval q18 (ieval q23 (ieval q27 q57))) (q73 i)) q81 :) :);
                                                                                 (@plot_fun q70 (fun i => NSA.Obj.El q13) (fun i => q55) q15 q16 (fun i => instLawElInternalSpaceDyn q13) (fun i x => instLawForallHom) (fun i x x_1 => q12
                                                                                 (ieval q18 (ieval q23 (ieval q27 q57))) x) q83 :) :); (CanCombine.mk @q64 @q69 q85 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q37 q56) q86
                                                                                 (@plot_proof q26 _ q86) :) :); (@plot_fun q22 (fun i => Legal (q12 (ieval q18 (ieval q23 i)))) (fun i x => Flag (q4 (ieval q7 (ieval q11 (ieval q18
                                                                                 (ieval q23 i)))))) q21 (space C) (fun i => instLawTrivialSpaceUnit (Legal (q12 (ieval q18 (ieval q23 i))))) (fun i x => instLawSpace) (fun i l => combine (q8
                                                                                 (ieval q11 (ieval q18 (ieval q23 i)))) (q8 (ieval q11 (ieval q18 (ieval q23 i)))) (fun x x_1 => q12 (ieval q18 (ieval q23 i)) x) (q121 (q12 (ieval q18
                                                                                 (ieval q23 i))) (q19 (ieval q23 i)) (q24 i) l)) q88 :) :); (@plot_fun q17 (fun i => ∀ ⦃x : NSA.Obj.El q13⦄, Scale.Mod G x → Scale.Mod G (q12 (ieval q18 i) x))
                                                                                 (fun i x => Legal (q12 (ieval q18 i)) → Flag (q4 (ieval q7 (ieval q11 (ieval q18 i))))) q21 (Space.hom q21 (space C)) (fun i => instLawTrivialSpaceUnit
                                                                                 (∀ ⦃x : NSA.Obj.El q13⦄, Scale.Mod G x → Scale.Mod G (q12 (ieval q18 i) x))) (fun i x => instLawForallHom) (fun i b l => combine (q8 (ieval q11 (ieval q18 i)))
                                                                                 (q8 (ieval q11 (ieval q18 i))) (fun x x_1 => q12 (ieval q18 i) x) (q121 (q12 (ieval q18 i)) (q19 i) b l)) q123 :) :); (@plot_fun q10 (fun i => Monotone
                                                                                 (q12 i)) (fun i x => (∀ ⦃x : NSA.Obj.El q13⦄, Scale.Mod G x → Scale.Mod G (q12 i x)) → Legal (q12 i) → Flag (q4 (ieval q7 (ieval q11 i)))) q21 q126 (fun i =>
                                                                                 instLawTrivialSpaceUnit (Monotone (q12 i))) (fun i x => instLawForallHom) (fun i m b l => combine (q8 (ieval q11 i)) (q8 (ieval q11 i)) (fun x x_1 => q12 i x)
                                                                                 (q121 (q12 i) m b l)) q125 :) :); (@plot_fun q6 (fun i => NSA.Obj.El q13 → NSA.Obj.El q13) (fun i x =>
                                                                                 Monotone x → (∀ ⦃x_1 : NSA.Obj.El q13⦄, Scale.Mod G x_1 → Scale.Mod G (x x_1)) → Legal x → Flag (q4 (ieval q7 i))) q16 q129 (fun i => instLawForallHom)
                                                                                 (fun i x => instLawForallHom) (fun i f m b l => combine (q8 i) (q8 i) (fun x x_1 => f x) (q121 f m b l)) q128 :) :); (@plot_fun q2 (fun i => Flag (q4 i))
                                                                                 (fun i x => (f : NSA.Obj.El q13 → NSA.Obj.El q13) → Monotone f → (∀ ⦃x : NSA.Obj.El q13⦄, Scale.Mod G x → Scale.Mod G (f x)) → Legal f → Flag (q4 i))
                                                                                 (space C) q132 (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X f m b l => combine X X (fun x x_1 => f x) (q121 f m b l)) q131 :) :);
                                                                                 (@plot_fun q1 (fun i => HX.Obj C) (fun i x =>
                                                                                    Flag x → (f : NSA.Obj.El q13 → NSA.Obj.El q13) → Monotone f → (∀ ⦃x : NSA.Obj.El q13⦄, Scale.Mod G x → Scale.Mod G (f x)) → Legal f → Flag x)
                                                                                    (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom (space C) q132) (fun i =>
                                                                                    instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} X f m b l => combine X X (fun x x_1 => f x) (q121 f m b l)) q134 :))

variable {p : ℝˢ → ℝˢ} {m : Monotone p} {b : ∀ ⦃x⦄, G.Mod x → G.Mod (p x)} {l : Legal p}

theorem cut_rescore_le {t u} :
    (X.rescore p m b l).cut t ≤ u ↔ ∀ a, t ≤ p a → X.cut a ≤ u := by
  rw [rescore,cut_combine_le]
  exact ⟨fun h a e => (inf_idem _).symm.le.trans (h a a e),
    fun h a _ e => inf_le_left.trans (h a e)⟩

theorem le_cut_rescore {a t} (h : t ≤ p a) :
    X.cut a ≤ (X.rescore p m b l).cut t :=
  cut_rescore_le.mp le_rfl a h

theorem On.rescore (hx : X.On s) (w : ∀ a ∈ s, p a ∈ r) :
    (X.rescore p m b l).On r :=
  hx.combine hx (fun a e _ _ => w a e)

theorem Within.rescore {a c} (hx : X.Within a c) :
    (X.rescore p m b l).Within (p a) (p c) :=
  hx.combine hx

theorem rescore_mono (hx : X ≤ Y) :
    X.rescore p m b l ≤ Y.rescore p m b l := combine_mono hx hx


/- For a rescore, compute back a cut of X on the given grain. -/
open HMeasure in
def back (s : Grain G) (p : ℝˢ → ℝˢ) (t : ℝˢ) : ℝˢ :=
  Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × (ℝ → ℝ)) × Finset ℝ) (fun ρ => ℝ) (fun ρ => let v := {i ∈ (delta% ρ.2) | (delta% (delta% (delta% ρ.1).1).2) ≤ (delta% (delta% ρ.1).2) i};
    if h : Finset.Nonempty v then Finset.min' v h else Grain.high (delta% ρ.2) + 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × (ℝ → ℝ)) (fun ρ => Finset ℝ) (HFinset (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ → ℝ)
    (Arr (fixed ℝ) (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty t) (padPack (count s.points) p)) (delta% s.1)) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := fixed ℝ
       have q22 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :);
         have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => ℝ) q5 (@Transfer.tr_std q1 Type ℝ) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :); have q20 := (fun
         (q2 : ShelfModel.Sample → Finset ℝ) (q3 : NSA.Rep q1 s.points q2) => have q18 := (fun (q8 : ShelfModel.Sample → ℝ → ℝ) (q9 : NSA.Rep q1 (padPack (count s.points) p) q8) => have q16 := (fun (q10 : ShelfModel.Sample → ℝ)
         (q11 : NSA.Rep q1 t q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q10 (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ → ℝ) (Arr q4 q4) _ (padPack
         (count s.points) p) _ q8 q12 q9 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) (HFinset q4) _ s.points _ q2 q13 q3 :); have q15 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : PUnit.{1}) × ℝ) × (ℝ → ℝ)) × Finset ℝ)
         (fun ρ => ℝ) (fun ρ => let v := {i ∈ ρ.2 | ρ.1.1.2 ≤ ρ.1.2 i}; if h : Finset.Nonempty v then Finset.min' v h else Grain.high ρ.2 + 1) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × (ℝ → ℝ)) (fun ρ => Finset ℝ) (HFinset q4)
         (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ → ℝ) (Arr q4 q4) (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q4 Transfer.Prog.empty t) (padPack (count s.points) p)) s.points) q4 (fun i =>
         ⟨⟨⟨PUnit.unit, q10 i⟩, q8 i⟩, q2 i⟩) q14 (@Transfer.tr_std q1 Type ℝ) :); (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q16 :) :); (Transfer.dischargeFixed _ _
         (Arr q4 q4) _ _ q7 q18 :) :); (Transfer.dischargeFixed _ _ (HFinset q4) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1)
                                          (@Transfer.tr_std q1 Type ℝ))) q20 :)
       exact Transfer.doneClose _ _ q22))

open HMeasure in
theorem back_le (m : Monotone p) {a t} (w : a ∈ s) (l : Legal p) :
    back s p t ≤ a ↔ t ≤ p a := by
  have hp : ∀ x ∈ s, padPack (count s.points) p x = p x := by
    intro x hx
    exact padPack_spec _ l x (by rwa [supp_count])
  unfold back
  let f := padPack (count s.points) p
  change ∀ x ∈ s, f x = p x at hp
  have k : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x ≤ f y := by
    intro x hx y hy e
    rw [hp x hx,hp y hy]; exact m e
  rw [← hp a w]
  have h := Grain.le_hi w
  (suffices q0 : ∀ (capture : Finset ℝ) {a : ℝ}, a ∈ capture → a ≤ Grain.high capture → ∀ (capture_1 : ℝ → ℝ), (∀ x ∈ capture, ∀ y ∈ capture, x ≤ y → capture_1 x ≤ capture_1 y) → ∀ {t : ℝ}, (have v := {i ∈ capture | t ≤ capture_1 i};
     if h : Finset.Nonempty v then Finset.min' v h else Grain.high capture + 1) ≤ a ↔ t ≤ capture_1 a from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed ℝ
      let q5 := HFinset q4
      let q8 := GermKit.U.standard Type
      let q27 := Arr q4 q4
      let q28 := padPack (count s.points) p
      let q79 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℝ) × (ℝ → ℝ)) (fun ρ => Finset ℝ) q5 (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ → ℝ) q27 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        ℝ) q4 Transfer.Prog.empty t) q28) s.points
      have q86 := fun (q66 : ShelfModel.Stage) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q66) (@Transfer.tr_std q66 Type ℝ) :); have q70 := (Transfer.Prog.models_push _
        (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) q69 (@Transfer.tr_std q66 Type ℝ) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q84 := (fun (q67 : ShelfModel.Sample → Finset ℝ)
        (q68 : NSA.Rep q66 s.points q67) => have q83 := (fun (q72 : ShelfModel.Sample → ℝ → ℝ) (q73 : NSA.Rep q66 q28 q72) => have q81 := (fun (q74 : ShelfModel.Sample → ℝ) (q75 : NSA.Rep q66 t q74) =>
        have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ t _ q74 (@Transfer.Prog.models_empty q66) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ → ℝ) q27 _ q28 _ q72 q76 q73 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ q67 q77 q68 :); have q80 := (@Transfer.Prog.fits q66 ((_ : (_ : (_ : PUnit.{1}) × ℝ) × (ℝ → ℝ)) × Finset ℝ) (fun ρ => ℝ) (fun ρ =>
        let v := {i ∈ ρ.2 | ρ.1.1.2 ≤ ρ.1.2 i}; if h : Finset.Nonempty v then Finset.min' v h else Grain.high ρ.2 + 1) q79 q4 (fun i => ⟨⟨⟨PUnit.unit, q74 i⟩, q72 i⟩, q67 i⟩) q78 (@Transfer.tr_std q66 Type ℝ) :);
        (Transfer.doneBase q66 _ q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 Type ℝ) q81 :) :); (Transfer.dischargeFixed _ _ q27 _ _ q71 q83 :) :);
        (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q66 _ _ _ _ (@Transfer.Prog.models_push q66 (PUnit.{1}) _ q8 _ q4 _ _ (@Transfer.Prog.models_empty q66) (@Transfer.tr_std q66 Type ℝ))) q84 :)
      have q88 := Transfer.doneClose _ _ q86
      have q114 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ) :); have q112 := (fun
        (q2 : ShelfModel.Sample → Finset ℝ) (q3 : NSA.Rep q1 s.points q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ q2 q9 q3 :); have q110 := (fun (q6 : ShelfModel.Sample → ℝ)
        (q7 : NSA.Rep q1 a q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ a _ q6 q10 q7 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q11 :); have q109 := (fun (q13 : Reidx q1)
        (q14 : ∀ (i : ShelfModel.Sample), q6 (q13.run i) ∈ q2 (q13.run i)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q6 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q7 q13) :);
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Finset ℝ) q5 _ s.points _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Grain.hi._proof_1 G s) _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (Grain.hi s) _ (fun i => Grain.high (q2 (q13.run i))) q15 q17 :); have q19 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q18 :); have q108 := (fun (q20 : Reidx q13.stage) (q21 : ∀ (i : ShelfModel.Sample), q6 (q13.run (q20.run i)) ≤ Grain.high (q2 (q13.run (q20.run i)))) => have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage Type ℝ) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) q22 (@Transfer.tr_std q20.stage Type ℝ) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q107 := (fun (q25 : ShelfModel.Sample → ℝ → ℝ) (q26 : NSA.Rep q20.stage q28 q25) => have q60 := (fun (q29 : NSA.Obj.El q4) (q30 : Reidx q20.stage)
        (q31 : ShelfModel.Sample → ℝ) (q32 : NSA.Rep q30.stage q29 q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q30.stage) (@Transfer.tr_std q30.stage Type ℝ) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ (fun i => q2 (q13.run (q20.run (q30.run i)))) q33 (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q20) q30) :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2) q4 _ q29 _ q31 q34 q32 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q35 :); have q58 := (fun (q37 : NSA.Obj.El q4) (q38 : Reidx q30.stage) (q39 : ShelfModel.Sample → ℝ)
        (q40 : NSA.Rep q38.stage q37 q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage Type ℝ) :); have q42 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q13) q20) q30) q38 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q5 _ s.points _ (fun i => q2 (q13.run (q20.run (q30.run (q38.run i))))) q41 q42 :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q4 _ q37 _ q39 q43 q40 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q29 _
        (fun i => q31 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q32 q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q37 _ q39 q46 q40 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) q41 (@Transfer.tr_std q38.stage Type ℝ) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q27 _ f _ (fun i =>
        q25 (q30.run (q38.run i))) q49 (Rep.reidx (Rep.reidx q26 q30) q38) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ q29 _ (fun i => q31 (q38.run i)) q50 (Rep.reidx q32 q38) :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q4 f q29) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ieval f q29) _ (fun i => q25 (q30.run (q38.run i)) (q31 (q38.run i)))
        (@Transfer.Prog.models_empty q38.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q4 f q37) _ (@Transfer.Prog.models_push _ _ _ q4 _ q37 _ q39 q50 q40) :); have q55 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ (ieval f q37) _ (fun i => q25 (q30.run (q38.run i)) (q39 i)) q53 q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); (Transfer.tr_arrow _ _ _ _ q45
        (Transfer.tr_arrow _ _ _ _ q48 q56) :) :); have q59 := (Transfer.tr_all _ _ (fun y => y ∈ s → q29 ≤ y → ieval f q29 ≤ ieval f y) (fun i y => y ∈ q2 (q13.run (q20.run (q30.run i))) → q31 i ≤ y → q25 (q30.run i) (q31 i) ≤ q25
        (q30.run i) y) (@Transfer.tr_std q30.stage Type ℝ) q58 :); (Transfer.tr_arrow _ _ _ _ q36 q59 :) :); have q61 := (Transfer.tr_all _ _ (fun x => x ∈ s → ∀ y ∈ s, x ≤ y → ieval f x ≤ ieval f y) (fun i x => x ∈ q2 (q13.run
        (q20.run i)) → ∀ y ∈ q2 (q13.run (q20.run i)), x ≤ y → q25 i x ≤ q25 i y) (@Transfer.tr_std q20.stage Type ℝ) q60 :); have q106 := (fun (q62 : Reidx q20.stage) (q63 : ∀ (i : ShelfModel.Sample), ∀ x ∈ q2 (q13.run (q20.run
        (q62.run i))), ∀ y ∈ q2 (q13.run (q20.run (q62.run i))), x ≤ y → q25 (q62.run i) x ≤ q25 (q62.run i) y) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) (@Transfer.Prog.models_empty q62.stage)
        (@Transfer.tr_std q62.stage Type ℝ) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q4 _ (fun i => ℝ) q93 (@Transfer.tr_std q62.stage Type ℝ) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q27 _ f _ (fun i => q25 (q62.run i)) q94 (Rep.reidx q26 q62) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q4 _ a _ (fun i => q6 (q13.run (q20.run (q62.run i)))) q95 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q13) q20) q62) :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q4 q4 f a) _ q96 :); have q104 := (fun (q64 : ShelfModel.Sample → ℝ) (q65 : NSA.Rep q62.stage t q64) =>
        have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ (@Transfer.Prog.models_push _ _ _ q5 _ s.points _ _ (@Transfer.Prog.models_push _ _ _ q27 _ q28 _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ t _ q64 (@Transfer.Prog.models_empty q62.stage) q65) (@Rep.reidx _ q27 _ q28 q25 q26 q62)) (@Rep.reidx _ q5 _ s.points _ (Rep.reidx (Rep.reidx q3 q13) q20) q62)) :); have q89 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ (Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × (ℝ → ℝ)) × Finset ℝ) (fun ρ => ℝ) (fun ρ => have v := {i ∈ ρ.2 | ρ.1.1.2 ≤ ρ.1.2 i};
        if h : Finset.Nonempty v then Finset.min' v h else Grain.high ρ.2 + 1) q79 q4 q88) _ (fun i => have v := {i_1 ∈ q2 (q13.run (q20.run (q62.run i))) | q64 i ≤ q25 (q62.run i) i_1};
        if h : Finset.Nonempty v then Finset.min' v h else Grain.high (q2 (q13.run (q20.run (q62.run i)))) + 1) (@Transfer.Prog.models_empty q62.stage) q87 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ a _ (fun i => q6
        (q13.run (q20.run (q62.run i)))) q89 (Rep.reidx (Rep.reidx (Rep.reidx q7 q13) q20) q62) :); have q91 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ t _ q64 (@Transfer.Prog.models_empty q62.stage) q65 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (ieval f a) _ (fun i => q25 (q62.run i) (q6 (q13.run (q20.run (q62.run i))))) q92 q97 :);
        have q99 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q98 :); have q102 := (fun (q100 : ShelfModel.Sample) => @q0 _ _ (q14 (q20.run (q62.run q100))) (q21 (q62.run q100)) _ (q63 q100) (q64 q100) :);
        have q103 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q91 q99) q102 :); (Transfer.doneBase q62.stage _ q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62.stage Type ℝ) q104 :) :);
        (Transfer.dischargeProof _ _ _ k _ q61 q106 :) :); (Transfer.dischargeFixed _ _ q27 _ _ q24 q107 :) :); (Transfer.dischargeProof _ _ _ h _ q19 q108 :) :); (Transfer.dischargeProof _ _ _ w _ q12 q109 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q110 :) :); (Transfer.dischargeFixed _ _ q5 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                                                       (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type ℝ))) q112 :)
      exact Transfer.doneClose _ _ q114); clear a t w k h; intro capture a w h capture k t)
  dsimp only
  split
  · next e =>
      exact ⟨fun b' => (Finset.mem_filter.mp (Finset.min'_mem _ e)).2.trans
        (k _ (Finset.mem_filter.mp (Finset.min'_mem _ e)).1 a w b'),
        fun he => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨w,he⟩)⟩
  · next e =>
      exact iff_of_false (not_le.mpr (h.trans_lt (lt_add_one _)))
        (fun g => e ⟨_,Finset.mem_filter.mpr ⟨w,g⟩⟩)

theorem On.cut_rescore_of (hx : X.On s) {t c} (h : ∀ a ∈ s, c ≤ a ↔ t ≤ p a) :
    (X.rescore p m b l).cut t = X.cut c := by
  apply le_antisymm
  · rw [cut_rescore_le]
    exact fun _ e => hx.le fun a w v => (h a w).mpr (e.trans (m v))
  · rcases le_or_gt c s.hi with v|v
    · rw [← hx.ceil v]
      exact le_cut_rescore ((h _ (Grain.ceil_mem v)).mp (Grain.le_ceil v))
    · rw [hx.high v]; exact bot_le

theorem On.cut_rescore (hx : X.On s) {t} :
    (X.rescore p m b l).cut t = X.cut (back s p t) :=
  hx.cut_rescore_of fun _ w => back_le m w l

theorem cut_rescore_of {t c} (h : ∀ a, c ≤ a ↔ t ≤ p a) :
    (X.rescore p m b l).cut t = X.cut c :=
  let ⟨_,hx⟩ := X.grain; hx.cut_rescore_of fun _ _ => h _

theorem _root_.OAI.NumberTheory.RankCircuits.HX.CutMap.map_rescore
    {κ₁ : HX.Sig G} {D : HX G κ₁} {W : D.Obj} (g : CutMap V W) (X : V.Flag) :
    g.map (X.rescore p m b l) = (g.map X).rescore p m b l := by
  obtain ⟨_,hx⟩ := X.grain
  ext1
  rw [CutMap.cut_map,hx.cut_rescore,(hx.map g).cut_rescore,CutMap.cut_map]

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
