-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Frames

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

namespace Sends
variable (h : Sends r s f f')

theorem id (h : Partial r) : Sends r r (Hom.id _) (Hom.id _) :=
  ⟨h,h,by simp⟩
theorem zero (h : Partial r) (k : Partial s) : Sends r s 0 0 :=
  ⟨h,k,by simp [Match.zero]⟩

include h

theorem eq {g g'} (k : Sends r s g g') (e : f = g) : f' = g' := by
  subst g
  ext x'
  obtain ⟨x,m⟩ := h.source.lift x'
  exact h.target.eq (h.sends m) (k.sends m)

theorem zero_of (e : f = 0) : f' = 0 :=
  h.eq (zero h.source h.target) e

theorem add {g g'} (k : Sends r s g g') : Sends r s (f+g) (f'+g') :=
  ⟨h.source,h.target,fun m => by simpa using (h.sends m).add (k.sends m)⟩

theorem sub {g g'} (k : Sends r s g g') : Sends r s (f-g) (f'-g') :=
  ⟨h.source,h.target,fun m => by simpa using (h.sends m).sub (k.sends m)⟩

theorem comp {g g'} (k : Sends t r g g') : Sends t s (f.comp g) (f'.comp g') :=
  ⟨k.source,h.target,fun m => by simpa using h.sends (k.sends m)⟩

theorem high (hr : Frames r L U) (hs : Frames s K V) : f.image U ≤ V :=
  Hom.image_le.mpr (fun _ _ u => by
    obtain ⟨_,m⟩ := hr.post u
    exact Hom.mem_preimage.mpr (hs.upper (h.sends m)))

theorem low (hr : Frames r L U) (hs : Frames s K V) : f.image L ≤ K :=
  Hom.image_le.mpr (fun _ _ l => Hom.mem_preimage.mpr <|
    hs.lower.mp (by simpa using h.sends (hr.lower.mpr l)))

theorem down_le (D : X.Sub) : f'.image (r.down D) ≤ s.down (f.image D) := by
  rw [Hom.image_le]
  intro _ _ a
  obtain ⟨_,d,m⟩ := mem_down.mp a
  exact Hom.mem_preimage.mpr <| (h.sends m).down (f.mem_image_of_mem d)

theorem image_down (hr : Frames r L U) {D} (d : D ≤ U) :
    f'.image (r.down D) = s.down (f.image D) := by
  refine le_antisymm (h.down_le D) ?_
  intro _ _ a
  obtain ⟨_,i,m⟩ := mem_down.mp a
  obtain ⟨x,l,rfl⟩ := Hom.mem_image.mp i
  obtain ⟨_,n⟩ := hr.post (d l)
  exact Hom.mem_image.mpr ⟨_,n.down l,h.target.eq (h.sends n) m⟩

theorem range (hr : Frames r L U) : f'.range = s.down (f.image U) := by
  rw [← h.image_down hr le_rfl,hr.down,Hom.image_top]

theorem surj (hr : Frames r L U) (hs : Frames s K V) (e : f.image U = V) :
    f'.Surjective := by
  rw [Hom.surjective_iff_dim_le_rank,Hom.rank,h.range hr,e,hs.down,Sub.dim_top]

/-- Preimage descends when lower and upper are strict. -/
theorem ker
    (hr : Frames r L U) (hs : Frames s K V)
    (i : f.image U ⊓ K ≤ f.image L) :
    f'.ker = r.down f.ker := by
  ext x'
  rw [Hom.mem_ker,mem_down]
  constructor
  · intro e
    obtain ⟨x,m⟩ := h.source.lift x'
    obtain ⟨y,l,eq⟩ := Hom.mem_image.mp <| i <| Sub.mem_inf.mpr
      ⟨f.mem_image_of_mem (hr.upper m),(hs.lower_iff (h.sends m)).mpr e⟩
    exact ⟨x-y,by simp [eq],by simpa using m.sub (hr.lower.mpr l)⟩
  · rintro ⟨_,a,m⟩
    exact (hs.lower_iff (h.sends m)).mp (by simp [Hom.mem_ker.mp a])

theorem dim_range
    (hr : Frames r L U) (hs : Frames s K V)
    (i : f.image U ⊓ K ≤ f.image L) :
    f'.range.dim = (f.image U).dim - (f.image L).dim := by
  have le : L ≤ U := fun _ _ l => hr.upper (hr.lower.mpr l)
  rw [h.range hr,hs.dim_down,inf_eq_left.mpr (h.high hr hs),le_antisymm i
    (le_inf (f.image_mono le) (h.low hr hs))]

end Sends

/-- Condition to descend an arrow `f`. -/
structure Preserves (r : Trace X X') (s : Trace Y Y') (f : X ⟶ₕ Y) : Prop where
  source : Partial r
  target : Partial s
  dom_lower : DomLower f r s

theorem Preserves.between
    (hr : Frames r L U) (hs : Frames s K V)
    (low : f.image L ≤ K) (high : f.image U ≤ V) :
    Preserves r s f :=
  ⟨hr.toPartial,hs.toPartial,by rw [DomLower,hr.dom,hr.ker,hs.dom,hs.ker]; exact ⟨high,low⟩⟩

open Classical in
theorem Preserves.graph (h : Preserves r s f) :
    (s.after (f.graph.after r.inv)).IsGraph ⊤ := by
  have mem (x' y') : El.pair (s := ⊤) x' y' ∈ₕ s.after (f.graph.after r.inv) ↔
      ∃ x, Match r x x' ∧ Match s (f x) y' := by
    simp [Sub.mem_after,Match]
  refine ⟨?_,?_⟩
  · intro x'
    obtain ⟨x,m⟩ := h.source.lift x'
    obtain ⟨_,y⟩ := Sub.mem_dom.mp (h.dom_lower.1 (f.mem_image_of_mem m.dom))
    exact ⟨_, (mem ..).mpr ⟨_,m,y⟩⟩
  intro x' y' z' a b
  obtain ⟨x,m,p⟩ := (mem ..).mp a
  obtain ⟨u,n,q⟩ := (mem ..).mp b
  apply sub_eq_zero.mp
  apply h.target.eq (p.sub q)
  rw [← Hom.apply_sub]
  exact Sub.mem_ker.mp (h.dom_lower.2 (f.mem_image_of_mem (m.diff n)))

open Classical in
/-- Legal map constructor under a legal activation predicate. -/
def etch (r : Trace X X') (s : Trace Y Y') (f : X ⟶ₕ Y)
    (P : Prop) (h : P → Preserves r s f) : X' ⟶ₕ Y' :=
  if p : P then (s.after (f.graph.after r.inv)).toHom (h p).graph else 0

set_option maxRecDepth 100000 in
theorem legal_etch : Legal (@etch G κ C) := by unfold etch; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q6 := C.zoneSpace
                                                                      let q7 := Space.prod (internalSpace Dyn) (Space.prod q6 q6)
                                                                      have q83 := fun {q73 : HX.Obj C} {q74 : HX.Obj C} {q75 : HX.Obj C} {q76 : HX.Obj C} (q77 : Trace q73 q75) (q78 : Trace q74 q76) (q79 : Hom q73 q74) (q80 : Prop)
                                                                        (q81 : q80 → Preserves q77 q78 q79) (q82 : q80) => Preserves.graph (q81 q82)
                                                                      let q110 := Space.hom (internalSpace (fixed Prop)) (Space.hom (trivialSpace Unit) q6)
                                                                      let q113 := Space.hom q6 q110
                                                                      let q116 := Space.hom q6 q113
                                                                      let q119 := Space.hom q6 q116
                                                                      let q122 := Space.hom q7 q119
                                                                      let q125 := Space.hom q7 q122
                                                                      exact fun (q1 : Probe) => have q127 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q124 := (fun
                                                                        (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → HX.Obj C) (q11 : Plot q10) => have q121 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                        (Arr q12.obj q8.obj)) (q14 : NSA.Obj.El q12.obj → HX.Obj C) (q15 : Plot q14) => have q118 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj))
                                                                        (q18 : NSA.Obj.El q16.obj → HX.Obj C) (q19 : Plot q18) => have q115 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q16.obj))
                                                                        (q22 : (j : NSA.Obj.El q20.obj) → Trace (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 j))))) (q14 (ieval q17 (ieval q21 j)))) (q23 : Plot q22) => have q112 := (fun
                                                                        (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q20.obj)) (q26 : (j : NSA.Obj.El q24.obj) → Trace (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q25 j))))) (q18 (ieval q21
                                                                        (ieval q25 j)))) (q27 : Plot q26) => have q109 := (fun (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q24.obj)) (q30 : (j : NSA.Obj.El q28.obj) → Hom (q4 (ieval q9
                                                                        (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q29 j))))))) (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q25 (ieval q29 j))))))) (q31 : Plot q30) =>
                                                                        have q107 := (fun (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q28.obj)) (q34 : NSA.Obj.El q32.obj → Prop) (q35 : Plot q34) => have q101 := (fun (q36 : Probe)
                                                                        (q37 : NSA.Obj.El (Arr q36.obj q32.obj)) (q38 : ∀ (j : NSA.Obj.El q36.obj), q34 (ieval q37 j) → Preserves (q22 (ieval q25 (ieval q29 (ieval q33 (ieval q37 j))))) (q26
                                                                        (ieval q29 (ieval q33 (ieval q37 j)))) (q30 (ieval q33 (ieval q37 j)))) (q39 : Plot q38) => have q40 := (Plot.app (@legal_ieval_const q36.obj q32.obj q37 q36)
                                                                        (plot_id q36) :); have q72 := (fun (q41 : Probe) (q42 : NSA.Obj.El (Arr q41.obj q36.obj)) (q43 : ∀ (j : NSA.Obj.El q41.obj), q34 (ieval q37 (ieval q42 j)))
                                                                        (q44 : Plot q43) => have q45 := (Plot.app (@legal_ieval_const q41.obj q36.obj q42 q41) (plot_id q41) :); have q46 := (Plot.app
                                                                        (@legal_ieval_const q36.obj q32.obj q37 q41) q45 :); have q47 := (Plot.app (@legal_ieval_const q32.obj q28.obj q33 q41) q46 :); have q48 := (Plot.app
                                                                        (@legal_ieval_const q28.obj q24.obj q29 q41) q47 :); have q49 := (Plot.app (@legal_ieval_const q24.obj q20.obj q25 q41) q48 :); have q50 := (Plot.app
                                                                        (@legal_ieval_const q20.obj q16.obj q21 q41) q49 :); have q51 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q41) q50 :); have q52 := (Plot.app
                                                                        (@Sub.legal_toHom G κ C q41) (Plot.app (Plot.asLegal q15 q41) q51) :); have q53 := (Plot.app q52 (Plot.app (Plot.asLegal q19 q41) q50) :); have q54 := (Plot.app
                                                                        (@Sub.legal_after G κ C q41) (Plot.app (Plot.asLegal q15 q41) q51) :); have q55 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q41) q51 :);
                                                                        have q56 := (Plot.app q54 (Plot.app (Plot.asLegal q11 q41) q55) :); have q57 := (Plot.app q56 (Plot.app (Plot.asLegal q19 q41) q50) :); have q58 := (Plot.app q57
                                                                        (Plot.app (Plot.asLegal q27 q41) q48) :); have q59 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q41) q55 :); have q60 := (Plot.app q54 (Plot.app
                                                                        (Plot.asLegal q5 q41) q59) :); have q61 := (Plot.app q60 (Plot.app (Plot.asLegal q11 q41) q55) :); have q62 := (Plot.app (@Hom.legal_graph G κ C q41) (Plot.app
                                                                        (Plot.asLegal q5 q41) q59) :); have q63 := (Plot.app q62 (Plot.app (Plot.asLegal q11 q41) q55) :); have q64 := (Plot.app q63 (Plot.app (Plot.asLegal q31 q41) q47) :);
                                                                        have q65 := (Plot.app (@Sub.legal_inv G κ C q41) (Plot.app (Plot.asLegal q5 q41) q59) :); have q66 := (Plot.app q65 (Plot.app (Plot.asLegal q15 q41) q51) :);
                                                                        have q67 := (Plot.app q66 (Plot.app (Plot.asLegal q23 q41) q49) :); have q68 := (Plot.app q53 (Plot.app q58 (Plot.app (Plot.app q61 q64) q67)) :); have q70 := (fun
                                                                        (q69 : NSA.Obj.El q41.obj) => Preserves.graph (q38 _ (q43 q69)) :); (@Plot.app _ _ _ _ _ _ _ _ q68 q70 (@plot_proof q41 _ q70) :) :); have q84 := (@plot_fun q36
                                                                        (fun i => q34 (ieval q37 i)) (fun i x => Hom (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 (ieval q37 i))))))) (q18 (ieval q21 (ieval q25 (ieval q29
                                                                        (ieval q33 (ieval q37 i))))))) (trivialSpace Unit) q6 (fun i => instLawTrivialSpaceUnit (q34 (ieval q37 i))) (fun i x => Hom.instLawZoneSpace) (fun i h => Sub.toHom
                                                                        (Sub.after (q26 (ieval q29 (ieval q33 (ieval q37 i)))) (Sub.after (q30 (ieval q33 (ieval q37 i))).graph (Sub.inv (q22 (ieval q25 (ieval q29 (ieval q33
                                                                        (ieval q37 i)))))))) (q83 (q22 (ieval q25 (ieval q29 (ieval q33 (ieval q37 i))))) (q26 (ieval q29 (ieval q33 (ieval q37 i)))) (q30 (ieval q33 (ieval q37 i))) (q34
                                                                        (ieval q37 i)) (q38 i) h)) q72 :); have q98 := (fun (q85 : Probe) (q86 : NSA.Obj.El (Arr q85.obj q36.obj)) (q87 : ∀ (j : NSA.Obj.El q85.obj), ¬q34 (ieval q37
                                                                        (ieval q86 j))) (q88 : Plot q87) => have q89 := (Plot.app (@legal_ieval_const q85.obj q36.obj q86 q85) (plot_id q85) :); have q90 := (Plot.app
                                                                        (@legal_ieval_const q36.obj q32.obj q37 q85) q89 :); have q91 := (Plot.app (@legal_ieval_const q32.obj q28.obj q33 q85) q90 :); have q92 := (Plot.app
                                                                        (@legal_ieval_const q28.obj q24.obj q29 q85) q91 :); have q93 := (Plot.app (@legal_ieval_const q24.obj q20.obj q25 q85) q92 :); have q94 := (Plot.app
                                                                        (@legal_ieval_const q20.obj q16.obj q21 q85) q93 :); have q95 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q85) q94 :); have q96 := (Plot.app
                                                                        (@Hom.legal_zero G κ C q85) (Plot.app (Plot.asLegal q15 q85) q95) :); (Plot.app q96 (Plot.app (Plot.asLegal q19 q85) q94) :) :); have q99 := (@plot_fun q36 (fun i =>
                                                                        ¬q34 (ieval q37 i)) (fun i x => Hom (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 (ieval q37 i))))))) (q18 (ieval q21 (ieval q25 (ieval q29 (ieval q33
                                                                        (ieval q37 i))))))) (trivialSpace Unit) q6 (fun i => instLawTrivialSpaceUnit ¬q34 (ieval q37 i)) (fun i x => Hom.instLawZoneSpace) (fun i h => 0) q98 :);
                                                                        (@plot_dite _ _ _ _ _ (fun i => Classical.propDecidable (q34 (ieval q37 i))) _ _ (Plot.app (Plot.asLegal q35 q36) q40) q84 q99 :) :); have q105 := (fun
                                                                        (q102 : NSA.Obj.El q32.obj) (q103 : q34 q102 → Preserves (q22 (ieval q25 (ieval q29 (ieval q33 q102)))) (q26 (ieval q29 (ieval q33 q102))) (q30 (ieval q33 q102)))
                                                                        (q104 : q34 q102) => Preserves.graph (q103 q104) :); (@plot_fun q32 (fun i => q34 i → Preserves (q22 (ieval q25 (ieval q29 (ieval q33 i)))) (q26 (ieval q29
                                                                        (ieval q33 i))) (q30 (ieval q33 i))) (fun i x => Hom (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 i)))))) (q18 (ieval q21 (ieval q25 (ieval q29
                                                                        (ieval q33 i)))))) (trivialSpace Unit) q6 (fun i => instLawTrivialSpaceUnit (q34 i → Preserves (q22 (ieval q25 (ieval q29 (ieval q33 i)))) (q26 (ieval q29
                                                                        (ieval q33 i))) (q30 (ieval q33 i)))) (fun i x => Hom.instLawZoneSpace) (fun (i : NSA.Obj.El q32.obj) => fun (h : q34 i → Preserves (q22 (ieval q25 (ieval q29
                                                                        (ieval q33 i)))) (q26 (ieval q29 (ieval q33 i))) (q30 (ieval q33 i))) => @dite (Hom (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 (ieval q33 i)))))) (q18 (ieval q21
                                                                        (ieval q25 (ieval q29 (ieval q33 i)))))) (q34 i) (Classical.propDecidable (q34 i)) (fun p => Sub.toHom (Sub.after (q26 (ieval q29 (ieval q33 i))) (Sub.after (q30
                                                                        (ieval q33 i)).graph (Sub.inv (q22 (ieval q25 (ieval q29 (ieval q33 i))))))) (q105 i h p)) (fun p => 0)) q101 :) :); (@plot_fun q28 (fun i => Prop) (fun i x =>
                                                                        (x → Preserves (q22 (ieval q25 (ieval q29 i))) (q26 (ieval q29 i)) (q30 i)) → Hom (q14 (ieval q17 (ieval q21 (ieval q25 (ieval q29 i))))) (q18 (ieval q21 (ieval q25
                                                                        (ieval q29 i))))) (internalSpace (fixed Prop)) (Space.hom (trivialSpace Unit) q6) (fun i => instLawPropInternalSpaceFixed) (fun i x => instLawForallHom) (fun
                                                                        (i : NSA.Obj.El q28.obj) => fun (P : Prop) => fun (h : P → Preserves (q22 (ieval q25 (ieval q29 i))) (q26 (ieval q29 i)) (q30 i)) => @dite (Hom (q14 (ieval q17
                                                                        (ieval q21 (ieval q25 (ieval q29 i))))) (q18 (ieval q21 (ieval q25 (ieval q29 i))))) P (Classical.propDecidable P) (fun p => Sub.toHom (Sub.after (q26 (ieval q29 i))
                                                                        (Sub.after (q30 i).graph (Sub.inv (q22 (ieval q25 (ieval q29 i)))))) (q83 (q22 (ieval q25 (ieval q29 i))) (q26 (ieval q29 i)) (q30 i) P h p)) (fun p => 0)) q107 :) :);
                                                                        (@plot_fun q24 (fun i => Hom (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))))) (q10 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))))) (fun i x =>
                                                                        (P : Prop) → (P → Preserves (q22 (ieval q25 i)) (q26 i) x) → Hom (q14 (ieval q17 (ieval q21 (ieval q25 i)))) (q18 (ieval q21 (ieval q25 i)))) q6 q110 (fun i =>
                                                                        Hom.instLawZoneSpace) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q24.obj) => fun (f : Hom (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))))) (q10
                                                                        (ieval q13 (ieval q17 (ieval q21 (ieval q25 i)))))) => fun (P : Prop) => fun (h : P → Preserves (q22 (ieval q25 i)) (q26 i) f) => @dite (Hom (q14 (ieval q17 (ieval q21
                                                                        (ieval q25 i)))) (q18 (ieval q21 (ieval q25 i)))) P (Classical.propDecidable P) (fun p => Sub.toHom (Sub.after (q26 i) (Sub.after f.graph (Sub.inv (q22
                                                                        (ieval q25 i))))) (q83 (q22 (ieval q25 i)) (q26 i) f P h p)) (fun p => 0)) q109 :) :); (@plot_fun q20 (fun i => Trace (q10 (ieval q13 (ieval q17 (ieval q21 i)))) (q18
                                                                        (ieval q21 i))) (fun i x => (f : Hom (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 i))))) (q10 (ieval q13 (ieval q17 (ieval q21 i))))) → (P : Prop) → (P → Preserves
                                                                        (q22 i) x f) → Hom (q14 (ieval q17 (ieval q21 i))) (q18 (ieval q21 i))) q6 q113 (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun
                                                                        (i : NSA.Obj.El q20.obj) => fun (s : Trace (q10 (ieval q13 (ieval q17 (ieval q21 i)))) (q18 (ieval q21 i))) => fun (f : Hom (q4 (ieval q9 (ieval q13 (ieval q17
                                                                        (ieval q21 i))))) (q10 (ieval q13 (ieval q17 (ieval q21 i))))) => fun (P : Prop) => fun (h : P → Preserves (q22 i) s f) => @dite (Hom (q14 (ieval q17 (ieval q21 i)))
                                                                        (q18 (ieval q21 i))) P (Classical.propDecidable P) (fun p => Sub.toHom (Sub.after s (Sub.after f.graph (Sub.inv (q22 i)))) (q83 (q22 i) s f P h p)) (fun p =>
                                                                        0)) q112 :) :); (@plot_fun q16 (fun i => Trace (q4 (ieval q9 (ieval q13 (ieval q17 i)))) (q14 (ieval q17 i))) (fun i x => (s : Trace (q10 (ieval q13 (ieval q17 i)))
                                                                        (q18 i)) → (f : Hom (q4 (ieval q9 (ieval q13 (ieval q17 i)))) (q10 (ieval q13 (ieval q17 i)))) → (P : Prop) → (P → Preserves x s f) → Hom (q14 (ieval q17 i))
                                                                        (q18 i)) q6 q116 (fun i => Sub.instLawZoneSpace) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q16.obj) => fun (r : Trace (q4 (ieval q9 (ieval q13 (ieval q17 i))))
                                                                        (q14 (ieval q17 i))) => fun (s : Trace (q10 (ieval q13 (ieval q17 i))) (q18 i)) => fun (f : Hom (q4 (ieval q9 (ieval q13 (ieval q17 i)))) (q10 (ieval q13
                                                                        (ieval q17 i)))) => fun (P : Prop) => fun (h : P → Preserves r s f) => @dite (Hom (q14 (ieval q17 i)) (q18 i)) P (Classical.propDecidable P) (fun p => Sub.toHom
                                                                        (Sub.after s (Sub.after f.graph (Sub.inv r))) (q83 r s f P h p)) (fun p => 0)) q115 :) :); (@plot_fun q12 (fun i => HX.Obj C) (fun i x => (r : Trace (q4 (ieval q9
                                                                        (ieval q13 i))) (q14 i)) → (s : Trace (q10 (ieval q13 i)) x) → (f : Hom (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i))) → (P : Prop) → (P → Preserves r s f) → Hom
                                                                        (q14 i) x) q7 q119 (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q12.obj) => fun {Y' : HX.Obj C} => fun (r : Trace
                                                                        (q4 (ieval q9 (ieval q13 i))) (q14 i)) => fun (s : Trace (q10 (ieval q13 i)) Y') => fun (f : Hom (q4 (ieval q9 (ieval q13 i))) (q10 (ieval q13 i))) => fun (P : Prop) =>
                                                                        fun (h : P → Preserves r s f) => @dite (Hom (q14 i) Y') P (Classical.propDecidable P) (fun p => Sub.toHom (Sub.after s (Sub.after f.graph (Sub.inv r)))
                                                                        (q83 r s f P h p)) (fun p => 0)) q118 :) :); (@plot_fun q8 (fun i => HX.Obj C) (fun i x => {Y' : HX.Obj C} → (r : Trace (q4 (ieval q9 i)) x) → (s : Trace
                                                                        (q10 i) Y') → (f : Hom (q4 (ieval q9 i)) (q10 i)) → (P : Prop) → (P → Preserves r s f) → Hom x Y') q7 q122 (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x =>
                                                                        instLawForallHom) (fun (i : NSA.Obj.El q8.obj) => fun {X' : HX.Obj C} => fun {Y' : HX.Obj C} => fun (r : Trace (q4 (ieval q9 i)) X') => fun (s : Trace (q10 i) Y') =>
                                                                        fun (f : Hom (q4 (ieval q9 i)) (q10 i)) => fun (P : Prop) => fun (h : P → Preserves r s f) => @dite (Hom X' Y') P (Classical.propDecidable P) (fun p => Sub.toHom
                                                                        (Sub.after s (Sub.after f.graph (Sub.inv r))) (q83 r s f P h p)) (fun p => 0)) q121 :) :); (@plot_fun q2 (fun i => HX.Obj C) (fun i x => {X' Y' : HX.Obj C} → (r : Trace
                                                                        (q4 i) X') → (s : Trace x Y') → (f : Hom (q4 i) x) → (P : Prop) → (P → Preserves r s f) → Hom X' Y') q7 q125 (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x =>
                                                                        instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun {Y : HX.Obj C} => fun {X' : HX.Obj C} => fun {Y' : HX.Obj C} => fun (r : Trace (q4 i) X') => fun
                                                                        (s : Trace Y Y') => fun (f : Hom (q4 i) Y) => fun (P : Prop) => fun (h : P → Preserves r s f) => @dite (Hom X' Y') P (Classical.propDecidable P) (fun p => Sub.toHom
                                                                        (Sub.after s (Sub.after f.graph (Sub.inv r))) (q83 r s f P h p)) (fun p => 0)) q124 :) :);
                                                                        (@plot_fun q1 (fun i => HX.Obj C) (fun i x =>
                                                                           {Y X' Y' : HX.Obj C} → (r : Trace x X') → (s : Trace Y Y') → (f : Hom x Y) → (P : Prop) → (P → Preserves r s f) → Hom X' Y') q7 (Space.hom q7 q125) (fun i =>
                                                                           instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun {X : HX.Obj C} => fun {Y : HX.Obj C} =>
                                                                           fun {X' : HX.Obj C} => fun {Y' : HX.Obj C} => fun (r : Trace X X') => fun (s : Trace Y Y') => fun (f : Hom X Y) => fun (P : Prop) => fun (h : P → Preserves r s f) =>
                                                                           @dite (Hom X' Y') P (Classical.propDecidable P) (fun p => Sub.toHom (Sub.after s (Sub.after f.graph (Sub.inv r))) (q83 r s f P h p)) (fun p => 0)) q127 :))

theorem etch_spec {P : Prop} {h} (p : P) : Sends r s f (etch r s f P h) := by
  rw [etch,dif_pos p]
  refine ⟨(h p).source,(h p).target,?_⟩
  intro _ x x' m
  obtain ⟨y,a⟩ := Sub.mem_dom.mp ((h p).dom_lower.1 (f.mem_image_of_mem m.dom))
  have e : x'.pair y ∈ₕ s.after (f.graph.after r.inv) :=
    Sub.mem_after.mpr ⟨f x,Sub.mem_after.mpr ⟨x,by simpa [Match] using m, by simp⟩,by simpa using a⟩
  rw [Sub.toHom_apply.mpr e]
  exact a

end OAI.NumberTheory.RankCircuits.Square
