-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.ModelRange
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.PanelBar
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Portal

/-!
# Transporting the contour through a portal deck
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal.Deck
variable [H.Rolls] {V : Venue K R}
  {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}
  {d : Deck V D M}

variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}
  {a : R.Bundle X X'} {b : R.Bundle Y Y'}


variable [R.IsFree]

section
variable {v : FinPlace K} {obj : D.Obj} {loc : Tower (M v)}
  (a : R.Bundle X X') (l : d.cold.Link X obj)
  (k : (d.hot v).Link (X' (std v.1)) loc)

include l in
theorem exists_model (U : X.Sub) : ∃ r, k.Models (a.red (std v.1) U) r :=
  k.exists_models _ ⟨_,HX.Obj.Sub.free_obj.mpr (a.free_red (V.has v.1) U),(l.st_len U).bdd⟩

variable [R.Sound]

theorem model_rank {U : X.Sub} {r} (h : k.Models (a.red (std v.1) U) r) :
    r.rank = len (l.cut U) := by
  rw [r.rank_eq_idx k.base]
  apply HasSt.unique _ (l.st_len U)
  have eq := h.base_idx (brief_rollIm _ (HasSt.ofReal G 1).bdd)
  rw [k.base_down zero_le_one] at eq
  have nz : (Module.finrank ℚ K : G.R) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have fu := a.free_red (V.has v.1) U
  have fv : ((V.panel v _).image (a.red (std v.1) U)).Free (G.res t.bar)
      (U.dim / Module.finrank ℚ K) := by
    refine (V.panels v.1).free_image v.2 fu ?_
    rw [← mul_div_assoc, eq_div_iff nz]
    exact V.red a v.1 v.2 U
  have deep : 1 ≤ G.res t.bar := by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 qi2 qi3 _ _
                                     let q2 := Scale.res G t.bar
                                     have q3 := @Scale.instIsStrictOrderedRingR G
                                     let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                     have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) 0
                                       (Tropic.Op.sub q4 (Tropic.Step.one q4) q2) 7 rfl rfl
                                     have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) 1 q2 7 rfl rfl
                                     have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) 2
                                       (Tropic.Step.one q4) 7 rfl rfl
                                     have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 (Tropic.Step.one q4) q2)
                                     have q9 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q8)
                                     have q14 := Tropic.Lin.ofSmall _ _ true _ true _ _ q7 (@Iff.mp _ _ (@Iff.refl _) (@deep G κ C κH H t R K _ qi2 _ V D hotStage M d))
                                     have q16 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h => q2) fun h => Tropic.Step.one q4) }) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 1))) 1))) 7 rfl rfl
                                     have q17 := @deep_pos G κ C κH H t R _ _ qi2 qi3 V D hotStage M d
                                     have q18 := @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) q17
                                     have q20 := fun (q1 : ¬1 ≤ q2) => have q12 := (fun (q10 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Tropic.Step.one q4) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2)
                                       (@Tropic.Step.sign_cover q4 _ q10)) :); have q13 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 (Classical.byContradiction q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 7 2))) q14 (Tropic.Pack.spot (Nat.pow 7 0)) q13 :); (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (Tropic.Step.one q4) q2) (Tropic.fork q4 1 (fun h =>
                                                                                                       q2) fun h => Tropic.Step.one q4) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) q6 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
                                                                                                       (Nat.pow 7 0)))) (Tropic.Lin.plus _ _ _ _ _ q9 _ q15) 0 q16 q18 :)
                                     exact Classical.byContradiction q20)
  rw [Venue.leak, Venue.panel, St.cast_one,HX.Hom.image_sup,
    HX.Obj.Sub.leak_eq, sup_assoc,sup_idem, ← HX.Obj.Sub.leak_eq,
    Panels.leak_image] at eq
  erw [fv.leak_rollIm (a.free (V.has v.1)), max_eq_left zero_le_one,
    min_eq_left deep, one_mul, mul_div_cancel₀ _ nz] at eq
  exact eq

variable [(hotStage v).Strict]

theorem model_le {U W : X.Sub} {r s}
    (h : k.Models (a.red (std v.1) U) r)
    (i : k.Models (a.red (std v.1) W) s)
    (le : l.cut U ≤ l.cut W) : r ≤ s := by
  obtain ⟨q,e⟩ := exists_model a l k (U ⊓ W)
  have qr : q ≤ r := e.mono h (a.red_mono (V.has v.1) inf_le_left)
  have qs : q ≤ s := e.mono i (a.red_mono (V.has v.1) inf_le_right)
  rwa [← Tower.Sub.eq_of_rank qr (by
    rw [model_rank a l k h, model_rank a l k e,l.cut_inf,inf_eq_left.mpr le])]

theorem red_one :
    ∃ red : obj.Cut → loc.Sub, Monotone red ∧
      ∀ U, k.Models (a.red (std v.1) U) (red (l.cut U)) := by
  choose m hm using l.cut_surj
  choose r e using fun u => exists_model a l k (m u)
  refine ⟨r, fun u w le => model_le a l k (e u) (e w) (by simpa only [hm]),?_⟩
  intro U
  obtain ⟨s,g⟩ := exists_model a l k U
  rwa [le_antisymm
    (model_le a l k (e (l.cut U)) g (hm _).le)
    (model_le a l k g (e _) (hm _).ge)]
end


variable [R.Sound]

theorem contourLaw [∀ v, (hotStage v).Strict] (d : Deck V D M) : d.ContourLaw where
  exists_red a _ _ _ l k := by
    choose r h e using fun v => red_one a l (k v)
    exact ⟨r,h,e⟩

namespace Seed

variable {F : Contour D M} (s : d.Seed a F) (v : FinPlace K)
include s

theorem rank_red (u) : (F.red v u).rank = len u := by
  obtain ⟨U,rfl⟩ := s.cold.cut_surj u
  exact model_rank a s.cold (s.hot v) (s.red v U)

omit [R.IsFree] in
theorem red_top : F.red v ⊤ = ⊤ := by
  rw [← s.cold.cut_top]
  refine Heat.Link.Models.unique (s.red v _) ?_
  rw [a.red_top (V.has v.1)]
  exact Heat.Link.models_top _

omit [R.IsFree] in
theorem red_bot : F.red v ⊥ = ⊥ := by
  rw [← s.cold.cut_bot]
  refine Heat.Link.Models.unique (s.red v _) ?_
  rw [a.red_bot (V.has v.1)]
  exact Heat.Link.models_bot _

end OAI.NumberTheory.ShaFiniteness.RCPortal.Deck.Seed
