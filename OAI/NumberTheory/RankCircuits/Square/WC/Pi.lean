-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Spec
public import OAI.NumberTheory.RankCircuits.HX.Hyper

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace Curve

/-- Small products. -/
class HasPi {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} (W : Curve C H t) where
  pi' {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
      {A : I → C.Obj} {A' : I → HPrime → H.Obj} (α : ∀ i, W.Bundle (A i) (A' i)) :
    Legal A → Legal A' → Legal α → W.Bundle (Πₕ i, A i) (fun p => Πₕ i, A' i p)
  legal_pi' : Legal @pi'
  arrow_eval' {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
      {A : I → C.Obj} {A' : I → HPrime → H.Obj} (α : ∀ i, W.Bundle (A i) (A' i))
      (hA : Legal A) (hA' : Legal A') (hα : Legal α) (i : I) :
    (pi' α hA hA' hα).Arrow (α i) (Hom.eval A i) (fun _ => Hom.eval _ i)
  arrow_single' {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
      {A : I → C.Obj} {A' : I → HPrime → H.Obj} (α : ∀ i, W.Bundle (A i) (A' i))
      (hA : Legal A) (hA' : Legal A') (hα : Legal α) (i : I) :
    (α i).Arrow (pi' α hA hA' hα) (Hom.single A i) (fun p => Hom.single (fun j => A' j p) i)

end Curve

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable [W.HasPi] {I : NSA.Obj.{0}} [G.Small I] [t.r.Small I]
  {A B : I → C.Obj} {A' B' : I → HPrime → H.Obj}
  {α : ∀ i, W.Bundle (A i) (A' i)} {β : ∀ i, W.Bundle (B i) (B' i)}

variable (α)

def pi (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    W.Bundle (Πₕ i, A i) (fun p => Πₕ i, A' i p) :=
  HasPi.pi' α hA hA' hα

theorem legal_pi : Legal (@pi G _ C _ H t W _) :=
  HasPi.legal_pi'

theorem arrow_eval (i : I)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    (pi α hA hA' hα).Arrow (α i) (Hom.eval A i) (fun _ => Hom.eval _ i) :=
  HasPi.arrow_eval' α hA hA' hα i

theorem arrow_single (i : I)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    (α i).Arrow (pi α hA hA' hα) (Hom.single A i)
      (fun p => Hom.single (fun j => A' j p) i) :=
  HasPi.arrow_single' α hA hA' hα i

variable [W.Sound]

theorem spec_eval (hp : p ∈ t.primes) (i : I)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    (pi α hA hA' hα).Spec (α i) p (Hom.eval A i) (Hom.eval _ i) := by
  exact (arrow_eval (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α i).spec hp

theorem spec_single (hp : p ∈ t.primes) (i : I)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    (α i).Spec (pi α hA hA' hα) p (Hom.single A i)
      (Hom.single (fun j => A' j p) i) := by
  exact (arrow_single (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α i).spec hp

theorem red_pi (hp : p ∈ t.primes) (U : ∀ i, (A i).Sub)
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) (hU : Legal U) :
    (pi α hA hA' hα).red p (Sub.pi U) =
      Sub.pi (fun i => (α i).red p (U i)) := by
  ext x
  rw [Sub.mem_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (hA' J) a) (legal_auto p J))
    (hU := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_red J) (Plot.app (hA J) a)) (Plot.app (hA' J) a)) (Plot.app (hα J) a)) (legal_auto p J)) (Plot.app (hU J) a))]
  constructor
  · intro hx i
    exact Hom.map_mem ((spec_eval (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α hp i).red_maps (Hom.image_eval_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I) ..).le) hx
  · intro hx
    rw [← El.sum_single_eval (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (hA' J) a) (legal_auto p J)) x]
    exact Sub.sum_mem (hx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (Plot.app (Plot.app (hA' J) a) (legal_auto p J))) (legal_auto (Obj.pi fun j => A' j p) J)) (Plot.app
                                  (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app (hA' J_1) a) (legal_auto p J_1))) a)) (Plot.app
      (Plot.app (Plot.app (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app (hA' J_1) a) (legal_auto p J_1))) (legal_auto x J)) a)) _ (fun i =>
      Hom.map_mem ((spec_single (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α hp i).red_maps
      (Hom.image_le.mpr (Hom.preimage_single_pi (hA := by exact fun I => hA I) (hU := by exact fun I => hU I) ..).ge)) (hx i))

theorem spec_of_eval (hp : p ∈ t.primes)
    {f : X ⟶ₕ Πₕ i, A i} {f' : X' p ⟶ₕ Πₕ i, A' i p}
    (h : ∀ i, a.Spec (α i) p ((Hom.eval A i).comp f) ((Hom.eval _ i).comp f'))
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    a.Spec (pi α hA hA' hα) p f f' := by
  apply Spec.of_le hp
  rw [Sub.le_iff]
  intro x hx
  rw [Hom.mem_graph]
  ext i
  simpa using (h i).pull (a.arrow_fst (pi (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α)) ((arrow_eval (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I)
    (hα := by exact fun I => hα I) α i).comp
    (a.arrow_snd (pi (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α))) (by simp +contextual) x hx

theorem spec_of_single (hp : p ∈ t.primes)
    {f : (Πₕ i, A i) ⟶ₕ X} {f' : (Πₕ i, A' i p) ⟶ₕ X' p}
    (h : ∀ i, (α i).Spec a p (f.comp (Hom.single A i))
      (f'.comp (Hom.single (fun j => A' j p) i)))
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α) :
    (pi α hA hA' hα).Spec a p f f' := by
  apply Spec.of_ge hp
  rw [Sub.le_iff]
  intro x hx
  rw [show x = ((Hom.id _).pair f') x.fst by simp [Hom.mem_graph.mp hx],
    ← El.sum_single_eval (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (hA' J) a) (legal_auto p J)) x.fst, Hom.apply_sum
      (hx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (Plot.app (Plot.app (hA' J) a) (legal_auto p J))) (legal_auto (Obj.pi fun j => A' j p) J)) (Plot.app (Plot.app (Plot.app
                  (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app (hA' J_1) a) (legal_auto p J_1))) a)) (Plot.app (Plot.app (Plot.app (Plot.app
      (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app (hA' J_1) a) (legal_auto p J_1))) (legal_auto (El.fst x) J)) a)) ((Hom.id _).pair f')]
  refine Sub.sum_mem (hx := by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (legal_auto (Obj.pi fun i => A' i p) J)) (legal_auto (Obj.prod (Obj.pi fun i => A' i p) (X' p)) J))
                                 (legal_auto (Hom.pair (Hom.id (Obj.pi fun i => A' i p)) f') J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (Plot.app (Plot.app (hA' J) a) (legal_auto p J))) (legal_auto (Obj.pi fun i =>
    A' i p) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_single J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app (hA' J_1) a) (legal_auto p J_1))) a)) (Plot.app (Plot.app
    (Plot.app (Plot.app (Plot.app (El.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app (hA' J_1) a) (legal_auto p J_1))) (legal_auto (El.fst x) J)) a))) _ (fun i => ?_)
  have h₁ := ((spec_single (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α hp i).pair (h i)).red_maps
    (U:=⊤) (V:=f.graph) (by rw [Hom.image_le_iff]; simp)
  rw [(α i).red_top hp] at h₁
  simpa using Hom.map_mem h₁ (x:=x.fst.eval i) Sub.mem_top

theorem spec_pi (hp : p ∈ t.primes)
    {f : ∀ i, X ⟶ₕ A i} {f' : ∀ i, X' p ⟶ₕ A' i p}
    (h : ∀ i, a.Spec (α i) p (f i) (f' i))
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α)
    (hf : Legal f) (hf' : Legal f') :
    a.Spec (pi α hA hA' hα) p (Hom.pi f) (Hom.pi f') := by
  refine spec_of_eval (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α hp (fun i => ?_)
  rw [Hom.eval_comp_pi (hA := by exact fun I => hA I) (hf := by exact fun I => hf I), Hom.eval_comp_pi (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (hA' J) a) (legal_auto p J)) (hf := by exact fun I => hf' I)]
  exact h i

theorem spec_copi (hp : p ∈ t.primes)
    {f : ∀ i, A i ⟶ₕ X} {f' : ∀ i, A' i p ⟶ₕ X' p}
    (h : ∀ i, (α i).Spec a p (f i) (f' i))
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α)
    (hf : Legal f) (hf' : Legal f') :
    (pi α hA hA' hα).Spec a p (Hom.copi f) (Hom.copi f') := by
  refine spec_of_single (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α hp (fun i => ?_)
  rw [Hom.copi_comp_single (hA := by exact fun I => hA I) (hf := by exact fun I => hf I), Hom.copi_comp_single (hA := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (hA' J) a) (legal_auto p J))
    (hf := by exact fun I => hf' I)]
  exact h i

variable (β)

theorem spec_block (hp : p ∈ t.primes)
    {f : ∀ i, A i ⟶ₕ B i} {f' : ∀ i, A' i p ⟶ₕ B' i p}
    (h : ∀ i, (α i).Spec (β i) p (f i) (f' i))
    (hA : Legal A) (hA' : Legal A')
    (hα : Legal α)
    (hB : Legal B) (hB' : Legal B')
    (hβ : Legal β)
    (hf : Legal f) (hf' : Legal f') :
    (pi α hA hA' hα).Spec (pi β hB hB' hβ) p (Hom.block f) (Hom.block f') := by
  exact spec_pi (hA := by exact fun I => hB I) (hA' := by exact fun I => hB' I) (hα := by exact fun I => hβ I)
    (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.pi fun i => A i) J)) (Plot.app (hA J) a)) (Plot.app (hB J) a)) (Plot.app (hf J) a)) (Plot.app
    (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (hA J)) a))
    (hf' := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J) (legal_auto (Obj.pi fun i => A' i p) J)) (Plot.app (Plot.app (hA' J) a) (legal_auto p J))) (Plot.app (Plot.app
                 (hB' J) a) (legal_auto p J))) (Plot.app (hf' J) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_eval J) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small G I›)) (plot_fun fun J_1 r x a => Plot.app (Plot.app
    (hA' J_1) a) (legal_auto p J_1))) a)) β hp (fun i => (h i).comp (spec_eval (hA := by exact fun I => hA I) (hA' := by exact fun I => hA' I) (hα := by exact fun I => hα I) α hp i))

variable (I)

/-- Constant bundle product. -/
def copow (a : W.Bundle X X') :
    W.Bundle (Πₕ _ : I, X) (fun p => Πₕ _ : I, X' p) := by
  have : Legal X' := a.legal_hot
  exact pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hA' := by exact fun I_1 => plot_fun fun J r x a => this J) (hα := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (fun _ => a)

omit [W.Sound] in
set_option maxRecDepth 100000 in
theorem legal_copow :
    Legal (fun I [G.Small I] [t.r.Small I] X X' (a : W.Bundle X X') => a.copow I) := by
  unfold copow; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 let q18 := Space.prod (internalSpace Dyn) (Space.prod C.zoneSpace C.zoneSpace)
                 let q23 := internalSpace Dyn
                 let q24 := Space.hom q23 (Space.prod (internalSpace Dyn) (Space.prod H.zoneSpace H.zoneSpace))
                 let q29 := W.space
                 have q150 := @legal_hot G κC C κH H t W
                 have q161 := fun {q151 : HX.Obj C} (q152 : Obj) (q153 : Probe) => have q159 := (fun (q154 : Probe) (q155 : NSA.Obj.El (Arr q154.obj q153.obj)) (q156 : NSA.Obj.El q154.obj → NSA.Obj.El q152) (q157 : Plot q156) =>
                   @legal_auto _ _ _ (@Obj.instAllLegal G κC C) q151 q154 :); (@plot_fun q153 (fun i => NSA.Obj.El q152) (fun i x => HX.Obj C) q23 q18 (fun i => instLawElInternalSpaceDyn q152) (fun i x =>
                                                                                 instLawProdInternalSpaceDynZoneSpace) (fun i x => q151) q159 :)
                 have q172 := fun {q162 : HPrime → HX.Obj H} (q163 : Obj) (q164 : Legal q162) (q165 : Probe) => have q170 := (fun (q166 : Probe) (q167 : NSA.Obj.El (Arr q166.obj q165.obj)) (q168 : NSA.Obj.El q166.obj → NSA.Obj.El q163)
                   (q169 : Plot q168) => q164 q166 :); (@plot_fun q165 (fun i => NSA.Obj.El q163) (fun i x => HPrime → HX.Obj H) q23 q24 (fun i => instLawElInternalSpaceDyn q163) (fun i x => instLawForallHom) (fun i x => q162) q170 :)
                 have q185 := fun {q173 : HX.Obj C} {q174 : HPrime → HX.Obj H} (q175 : Obj) (q176 : W.Bundle q173 q174) (q177 : Probe) => have q183 := (fun (q178 : Probe) (q179 : NSA.Obj.El (Arr q178.obj q177.obj))
                   (q180 : NSA.Obj.El q178.obj → NSA.Obj.El q175) (q181 : Plot q180) => @legal_auto _ _ _ (@allLegal G κC C κH H t W q173 q174) q176 q178 :);
                   (@plot_fun q177 (fun i => NSA.Obj.El q175) (fun i x => W.Bundle q173 q174) q23 q29 (fun i => instLawElInternalSpaceDyn q175) (fun i x => W.law q173 q174) (fun i x => q176) q183 :)
                 let q190 := Space.hom q24 (Space.hom q29 q29)
                 let q193 := Space.hom q18 q190
                 let q196 := Space.hom (trivialSpace Unit) q193
                 exact fun (q1 : Probe) => have q198 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q195 := (fun (q6 : Probe) (q7 : NSA.Obj.El
                   (Arr q6.obj q2.obj)) (q8 : ∀ (j : NSA.Obj.El q6.obj), Scale.Small G (q4 (ieval q7 j))) (q9 : Plot q8) => have q192 := (fun (q10 : Probe) (q11 : NSA.Obj.El (Arr q10.obj q6.obj))
                   (q12 : ∀ (j : NSA.Obj.El q10.obj), Scale.Small t.r (q4 (ieval q7 (ieval q11 j)))) (q13 : Plot q12) => have q189 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q10.obj)) (q16 : NSA.Obj.El q14.obj → HX.Obj C)
                   (q17 : Plot q16) => have q187 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q14.obj)) (q21 : NSA.Obj.El q19.obj → HPrime → HX.Obj H) (q22 : Plot q21) => have q120 := (fun (q108 : Probe) (q109 : NSA.Obj.El
                   (Arr q108.obj q19.obj)) (q110 : NSA.Obj.El q108.obj) => fun (q111 : Probe) => have q117 := (fun (q112 : Probe) (q113 : NSA.Obj.El (Arr q112.obj q111.obj)) (q114 : NSA.Obj.El q112.obj → NSA.Obj.El (q4 (ieval q7 (ieval q11
                   (ieval q15 (ieval q20 (ieval q109 q110))))))) (q115 : Plot q114) => @legal_auto _ _ _ (@Obj.instAllLegal G κC C) (q16 (ieval q20 (ieval q109 q110))) q112 :); (@plot_fun q111 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q11
                   (ieval q15 (ieval q20 (ieval q109 q110))))))) (fun i x => HX.Obj C) q23 q18 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q109 q110))))))) (fun i x =>
                   instLawProdInternalSpaceDynZoneSpace) (fun i x => q16 (ieval q20 (ieval q109 q110))) q117 :) :); have q134 := (fun (q121 : Probe) (q122 : NSA.Obj.El (Arr q121.obj q19.obj)) (q123 : (j : NSA.Obj.El q121.obj) → W.Bundle
                   (q16 (ieval q20 (ieval q122 j))) (q21 (ieval q122 j))) (q124 : NSA.Obj.El q121.obj) => fun (q125 : Probe) => have q131 := (fun (q126 : Probe) (q127 : NSA.Obj.El (Arr q126.obj q125.obj))
                   (q128 : NSA.Obj.El q126.obj → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q122 q124))))))) (q129 : Plot q128) => @legal_hot G κC C κH H t W (q16 (ieval q20 (ieval q122 q124))) (q21 (ieval q122 q124))
                   (q123 q124) q126 :); (@plot_fun q125 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q122 q124))))))) (fun i x => HPrime → HX.Obj H) q23 q24 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7
                   (ieval q11 (ieval q15 (ieval q20 (ieval q122 q124))))))) (fun i x => instLawForallHom) (fun i x => q21 (ieval q122 q124)) q131 :) :); have q148 := (fun (q135 : Probe) (q136 : NSA.Obj.El (Arr q135.obj q19.obj))
                   (q137 : (j : NSA.Obj.El q135.obj) → W.Bundle (q16 (ieval q20 (ieval q136 j))) (q21 (ieval q136 j))) (q138 : NSA.Obj.El q135.obj) => have q144 := (@allLegal G κC C κH H t W (q16 (ieval q20 (ieval q136 q138))) (q21
                   (ieval q136 q138)) :); (fun (q139 : Probe) => have q145 := (fun (q140 : Probe) (q141 : NSA.Obj.El (Arr q140.obj q139.obj)) (q142 : NSA.Obj.El q140.obj → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20
                   (ieval q136 q138))))))) (q143 : Plot q142) => @legal_auto _ _ _ q144 (q137 q138) q140 :); (@plot_fun q139 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q136 q138))))))) (fun i x => W.Bundle
                   (q16 (ieval q20 (ieval q136 q138))) (q21 (ieval q136 q138))) q23 q29 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q136 q138))))))) (fun i x => W.law (q16 (ieval q20
                   (ieval q136 q138))) (q21 (ieval q136 q138))) (fun i x => q137 q138) q145 :) :) :); have q149 : (∀ (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q19.obj)) (q27 : (j : NSA.Obj.El q25.obj) → W.Bundle (q16 (ieval q20
                                                                                                        (ieval q26 j))) (q21 (ieval q26 j))), Plot q27 → Plot fun i => pi (fun x => q27 i) ((fun i => q120 q25 q26 i) i) ((fun i =>
                                                                                                        q134 q25 q26 q27 i) i) ((fun i => q148 q25 q26 q27 i) i)) := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q19.obj))
                   (q27 : (j : NSA.Obj.El q25.obj) → W.Bundle (q16 (ieval q20 (ieval q26 j))) (q21 (ieval q26 j))) (q28 : Plot q27) => have q30 := (Plot.app (@legal_ieval_const q25.obj q19.obj q26 q25) (plot_id q25) :);
                   have q31 := (Plot.app (@legal_ieval_const q19.obj q14.obj q20 q25) q30 :); have q32 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q25) q31 :); have q33 := (Plot.app
                   (@legal_ieval_const q10.obj q6.obj q11 q25) q32 :); have q34 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q25) q33 :); have q35 := (Plot.app (@legal_pi G κC C κH H t W qi1 q25) (Plot.app
                   (Plot.asLegal q5 q25) q34) :); have q38 := (fun (q36 : NSA.Obj.El q25.obj) => q8 (ieval q11 (ieval q15 (ieval q20 (ieval q26 q36)))) :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ q35 q38 (@plot_proof q25 _ q38) :);
                   have q41 := (fun (q40 : NSA.Obj.El q25.obj) => q12 (ieval q15 (ieval q20 (ieval q26 q40))) :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ q39 q41 (@plot_proof q25 _ q41) :); have q50 := (fun (q43 : Probe) (q44 : NSA.Obj.El
                   (Arr q43.obj q25.obj)) (q45 : (j : NSA.Obj.El q43.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 (ieval q44 j)))))))) (q46 : Plot q45) => have q47 := (Plot.app
                   (@legal_ieval_const q43.obj q25.obj q44 q43) (plot_id q43) :); have q48 := (Plot.app (@legal_ieval_const q25.obj q19.obj q26 q43) q47 :); have q49 := (Plot.app (@legal_ieval_const q19.obj q14.obj q20 q43) q48 :);
                   (Plot.app (Plot.asLegal q17 q43) q49 :) :); let q51 := (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 i)))))) :); have q52 := (@plot_fun q25 q51 (fun i x => HX.Obj C) q23 q18 (fun i =>
                   instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 i))))))) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => q16 (ieval q20 (ieval q26 i))) q50 :); have q59 := (fun
                   (q53 : Probe) (q54 : NSA.Obj.El (Arr q53.obj q25.obj)) (q55 : (j : NSA.Obj.El q53.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 (ieval q54 j)))))))) (q56 : Plot q55) => have q57 := (Plot.app
                   (@legal_ieval_const q53.obj q25.obj q54 q53) (plot_id q53) :); have q58 := (Plot.app (@legal_ieval_const q25.obj q19.obj q26 q53) q57 :); (Plot.app (Plot.asLegal q22 q53) q58 :) :); have q60 := (@plot_fun q25 q51
                   (fun i x => HPrime → HX.Obj H) q23 q24 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 i))))))) (fun i x => instLawForallHom) (fun i x => q21 (ieval q26 i)) q59 :);
                   have q66 := (fun (q61 : Probe) (q62 : NSA.Obj.El (Arr q61.obj q25.obj)) (q63 : (j : NSA.Obj.El q61.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 (ieval q62 j)))))))) (q64 : Plot q63) =>
                   have q65 := (Plot.app (@legal_ieval_const q61.obj q25.obj q62 q61) (plot_id q61) :); (Plot.app (Plot.asLegal q28 q61) q65 :) :); have q67 := (@plot_fun q25 q51 (fun i x => W.Bundle (q16 (ieval q20 (ieval q26 i))) (q21
                   (ieval q26 i))) q23 q29 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 i))))))) (fun i x => W.law (q16 (ieval q20 (ieval q26 i))) (q21 (ieval q26 i))) (fun i x =>
                   q27 i) q66 :); have q79 : (∀ (q68 : NSA.Obj.El q25.obj) (q69 : Probe), Plot fun (i : NSA.Obj.El q69.obj) (x : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 q68))))))) => q16 (ieval q20
                                    (ieval q26 q68))) := (fun (q68 : NSA.Obj.El q25.obj) => let q73 := (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 q68))))) :); (fun (q69 : Probe) => have q76 := (fun (q70 : Probe)
                   (q71 : NSA.Obj.El (Arr q70.obj q69.obj)) (q72 : NSA.Obj.El q70.obj → NSA.Obj.El q73) (q74 : Plot q72) => @legal_auto _ _ _ (@Obj.instAllLegal G κC C) (q16 (ieval q20 (ieval q26 q68))) q70 :); (@plot_fun q69 (fun i =>
                   NSA.Obj.El q73) (fun i x => HX.Obj C) q23 q18 (fun i => instLawElInternalSpaceDyn q73) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => q16 (ieval q20 (ieval q26 q68))) q76 :) :) :);
                   have q80 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (Plot.app q42 q52) q60) q67) q79 (@plot_proof q25 _ q79) :);
                   have q92 : (∀ (q81 : NSA.Obj.El q25.obj) (q82 : Probe), Plot fun (i : NSA.Obj.El q82.obj) (x : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 q81))))))) => q21 (ieval q26 q81)) := (fun
                   (q81 : NSA.Obj.El q25.obj) => let q86 := (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 q81))))) :); (fun (q82 : Probe) => have q89 := (fun (q83 : Probe) (q84 : NSA.Obj.El (Arr q83.obj q82.obj))
                   (q85 : NSA.Obj.El q83.obj → NSA.Obj.El q86) (q87 : Plot q85) => @legal_hot G κC C κH H t W (q16 (ieval q20 (ieval q26 q81))) (q21 (ieval q26 q81)) (q27 q81) q83 :); (@plot_fun q82 (fun i => NSA.Obj.El q86) (fun i x =>
                   HPrime → HX.Obj H) q23 q24 (fun i => instLawElInternalSpaceDyn q86) (fun i x => instLawForallHom) (fun i x => q21 (ieval q26 q81)) q89 :) :) :); have q93 := (@Plot.app _ _ _ _ _ _ _ _ q80 q92 (@plot_proof q25 _ q92) :);
                   have q106 : (∀ (q94 : NSA.Obj.El q25.obj) (q95 : Probe), Plot fun (i : NSA.Obj.El q95.obj) (x : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 q94))))))) => q27 q94) := (fun
                   (q94 : NSA.Obj.El q25.obj) => let q99 := (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 q94))))) :); let q101 := (q16 (ieval q20 (ieval q26 q94)) :); have q102 := (@allLegal G κC C κH H t W q101 (q21
                   (ieval q26 q94)) :); (fun (q95 : Probe) => have q103 := (fun (q96 : Probe) (q97 : NSA.Obj.El (Arr q96.obj q95.obj)) (q98 : NSA.Obj.El q96.obj → NSA.Obj.El q99) (q100 : Plot q98) => @legal_auto _ _ _ q102 (q27 q94) q96 :);
                   (@plot_fun q95 (fun i => NSA.Obj.El q99) (fun i x => W.Bundle q101 (q21 (ieval q26 q94))) q23 q29 (fun i => instLawElInternalSpaceDyn q99) (fun i x => W.law q101 (q21 (ieval q26 q94))) (fun i x => q27 q94) q103 :) :) :);
                   have q107 := (@plot_proof _ (fun (i : NSA.Obj.El q25.obj) => (Legal fun (x : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q26 i))))))) => q27 i)) q106 :);
                   (@Plot.app _ _ _ _ _ _ _ _ q93 q106 q107 :) :); (@plot_fun q19 (fun i => W.Bundle (q16 (ieval q20 i)) (q21 i)) (fun (i : NSA.Obj.El q19.obj) (x : W.Bundle (q16 (ieval q20 i)) (q21 i)) => W.Bundle (Obj.pi fun
                   (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 i)))))) => q16 (ieval q20 i)) fun (p : HPrime) => Obj.pi fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 i)))))) => q21 i p) q29 q29
                   (fun i => W.law (q16 (ieval q20 i)) (q21 i)) (fun i x => W.law (Obj.pi fun i_1 => q16 (ieval q20 i)) fun p => Obj.pi fun i_1 => q21 i p) (fun i a => have this := q150 a; pi (fun x => a) (q161 (q4 (ieval q7 (ieval q11
                   (ieval q15 (ieval q20 i)))))) (q172 (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 i))))) this) (q185 (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 i))))) a)) q149 :) :); (@plot_fun q14 (fun i => HPrime → HX.Obj H) (fun
                   (i : NSA.Obj.El q14.obj) (x : HPrime → HX.Obj H) => W.Bundle (q16 i) x → W.Bundle (Obj.pi fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 i))))) => q16 i) fun (p : HPrime) => Obj.pi fun (i : NSA.Obj.El (q4
                   (ieval q7 (ieval q11 (ieval q15 i))))) => x p) q24 (Space.hom q29 q29) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i X' a => have this := q150 a; pi (fun x => a) (q161 (q4 (ieval q7 (ieval q11
                   (ieval q15 i))))) (q172 (q4 (ieval q7 (ieval q11 (ieval q15 i)))) this) (q185 (q4 (ieval q7 (ieval q11 (ieval q15 i)))) a)) q187 :) :); (@plot_fun q10 (fun i => HX.Obj C) (fun (i : NSA.Obj.El q10.obj) (x : HX.Obj C) =>
                   (X' : HPrime → HX.Obj H) → W.Bundle x X' → W.Bundle (Obj.pi fun (i : NSA.Obj.El (q4 (ieval q7 (ieval q11 i)))) => x) fun (p : HPrime) => Obj.pi fun (i : NSA.Obj.El (q4 (ieval q7 (ieval q11 i)))) => X' p) q18 q190
                   (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i X X' a => have this := q150 a; pi (fun x => a) (q161 (q4 (ieval q7 (ieval q11 i)))) (q172 (q4 (ieval q7 (ieval q11 i))) this) (q185 (q4
                   (ieval q7 (ieval q11 i))) a)) q189 :) :); (@plot_fun q6 (fun i => Scale.Small t.r (q4 (ieval q7 i))) (fun (i : NSA.Obj.El q6.obj) (x : Scale.Small t.r (q4 (ieval q7 i))) =>
                   (X : HX.Obj C) → (X' : HPrime → HX.Obj H) → W.Bundle X X' → W.Bundle (Obj.pi fun (i : NSA.Obj.El (q4 (ieval q7 i))) => X) fun (p : HPrime) => Obj.pi fun (i : NSA.Obj.El (q4 (ieval q7 i))) => X' p) (trivialSpace Unit) q193
                   (fun i => instLawTrivialSpaceUnit (Scale.Small t.r (q4 (ieval q7 i)))) (fun i x => instLawForallHom) (fun i [Scale.Small t.r (q4 (ieval q7 i))] X X' a => have this := q150 a; pi (fun x => a) (q161 (q4 (ieval q7 i))) (q172
                   (q4 (ieval q7 i)) this) (q185 (q4 (ieval q7 i)) a)) q192 :) :); (@plot_fun q2 (fun i => Scale.Small G (q4 i)) (fun (i : NSA.Obj.El q2.obj) (x : Scale.Small G (q4 i)) => [Scale.Small t.r
                   (q4 i)] → (X : HX.Obj C) → (X' : HPrime → HX.Obj H) → W.Bundle X X' → W.Bundle (Obj.pi fun (i : NSA.Obj.El (q4 i)) => X) fun (p : HPrime) => Obj.pi fun (i : NSA.Obj.El (q4 i)) => X' p) (trivialSpace Unit) q196 (fun i =>
                   instLawTrivialSpaceUnit (Scale.Small G (q4 i))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q4 i)] [Scale.Small t.r (q4 i)] X X' a => have this := q150 a; pi (fun x => a) (q161 (q4 i)) (q172 (q4 i) this) (q185
                   (q4 i) a)) q195 :) :); (@plot_fun q1 (fun i => Obj) (fun (i : NSA.Obj.El q1.obj) (x : Obj) => [inst : Scale.Small G x] → [Scale.Small t.r x] → (X : HX.Obj C) → (X' : HPrime → HX.Obj H) → W.Bundle X X' → W.Bundle (Obj.pi
                                             fun (i : NSA.Obj.El x) => X) fun (p : HPrime) => Obj.pi fun (i : NSA.Obj.El x) => X' p) (internalSpace Dyn) (Space.hom (trivialSpace Unit) q196) (fun i => instLawElInternalSpaceDyn
                                             (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i I [Scale.Small G I] [Scale.Small t.r I] X X' a => have this := q150 a; pi (fun x => a) (q161 I) (q172 I this) (q185 I a)) q198 :))

theorem spec_diag (a : W.Bundle X X') (hp : p ∈ t.primes) :
    a.Spec (a.copow I) p (Hom.diag I X) (Hom.diag ..) := by
  have : Legal X' := a.legal_hot
  exact spec_of_eval (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hA' := by exact fun I_1 => plot_fun fun J r x a => this J) (hα := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (fun _ => a) hp
    (fun _ =>
    (a.spec_id hp).congr (by ext; simp) (by ext; simp))

theorem spec_codiag (a : W.Bundle X X') (hp : p ∈ t.primes) :
    (a.copow I).Spec a p (Hom.codiag I X) (Hom.codiag ..) := by
  have : Legal X' := a.legal_hot
  exact spec_of_single (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hA' := by exact fun I_1 => plot_fun fun J r x a => this J) (hα := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (fun _ => a) hp
    (fun _ =>
    (a.spec_id hp).congr (by ext; simp) (by ext; simp))

variable {I}

theorem spec_sum (hp : p ∈ t.primes)
    {f : I → (X ⟶ₕ Y)} {f' : I → (X' p ⟶ₕ Y' p)}
    (h : ∀ i, a.Spec b p (f i) (f' i))
    (hf : Legal f) (hf' : Legal f') :
    a.Spec b p (∑ₕ i, f i) (∑ₕ i, f' i) := by
  have : Legal Y' := b.legal_hot
  exact (b.spec_codiag I hp).comp (spec_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto Y J) (hA' := by exact fun I_1 => plot_fun fun J r x a => this J) (hα := by exact fun I_1 => plot_fun fun J r x a => legal_auto b J)
    (hf := by exact fun I => hf I) (hf' := by exact fun I => hf' I) (fun _ => b) hp h)
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
