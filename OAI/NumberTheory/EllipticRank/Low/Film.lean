-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Hall

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

attribute [local instance] topSmall

variable {r : Reel} {h : Hall r} {a b c : r.sig.Wire}
open Obj Cable

@[ext] structure Film (h : Hall r) (a : r.sig.Wire) where
  still : ∀ j, (h.room a j).Sub
  legal_still : Legal still

def Hall.filmSpace (h : Hall r) : Space.{2} :=
  (internalSpace Dyn.{0}).hom h.B.zoneSpace

namespace Film

instance : Law (Film h a) h.filmSpace := Law.pull still

instance : AllLegal (Film h a) := ⟨fun U => U.legal_still⟩

theorem legal_mk : Legal (@mk r h) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot (α := fun i => (Reel.sig r).Wire) (S := internalSpace Dyn) x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → (j : NSA.Obj.El h.J) → Obj.Sub (Hall.room h (x i) j)), Plot
    (α := fun i => (j : NSA.Obj.El h.J) → Obj.Sub (Hall.room h (x i) j)) (S := Space.hom (internalSpace Dyn) h.B.zoneSpace) x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), Legal (x_1 i)), Plot (α := fun i => Legal (x_1 i))
    (S := trivialSpace Unit) x_2 → Plot (α := fun i => Film h (x i)) (S := Hall.filmSpace h) fun i => { still := x_1 i, legal_still := x_2 i } from fun I => plot_fun (α := fun i => (Reel.sig r).Wire) (β := fun i x =>
    (still : (j : NSA.Obj.El h.J) → Obj.Sub (Hall.room h x j)) → Legal still → Film h x) fun J r_1 x a => plot_fun (α := fun i => (j : NSA.Obj.El h.J) → Obj.Sub (Hall.room h (x i) j)) (β := fun i x_1 => Legal x_1 → Film h (x i))
    fun J_1 r_2 x_1 a_1 => plot_fun (α := fun i => Legal (x_1 i)) (β := fun i x_2 => Film h (x (ieval r_2 i))) fun J_2 r_3 x_2 a_2 => p4h J_2 (fun j => x (ieval r_2 (ieval r_3 j))) (Plot.reindex (α := fun j => (Reel.sig r).Wire)
    (Plot.reindex (α := fun i => (Reel.sig r).Wire) a r_2) r_3) (fun j => x_1 (ieval r_3 j)) (Plot.reindex (α := fun i => (j : NSA.Obj.El h.J) → Obj.Sub (Hall.room h (x (ieval r_2 i)) j)) a_1 r_3) x_2 a_2
  refine fun P a ha U hU e he => (?_ : Plot (α := fun i => Film h (a i)) (S := Hall.filmSpace h) fun i => { still := U i, legal_still := e i })
  exact hU

theorem legal_still_fn : Legal (@still r h) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Film h (x i)), Plot x_1 → Plot fun i => (x_1 i).still from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 =>
    p4h J_1 (fun j => x (ieval r_2 j)) (Plot.reindex a r_2) x_1 a_1
  refine fun P a ha U hU => (?_ : Plot fun i => (U i).still)
  exact hU

def montage (U : Film h a) : (h.box a).Sub :=
  Sub.pi U.still

theorem legal_montage : Legal (@montage r h) := by unfold montage; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_pi J_1) (legal_auto h.J J_1)) (plot_proof fun i =>
                                                     h.small)) (Plot.app (Hall.legal_room h J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) (Plot.app (Plot.app (legal_still_fn J_1) (Plot.app
  (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)

@[simp] theorem mem_montage {s : Obs r.G} [s.q.Small h.J] (U : Film h a)
    (x : (h.box a).El s) :
    x ∈ₕ U.montage ↔ ∀ j, x.eval j ∈ₕ U.still j := by
  unfold montage
  exact Sub.mem_pi (by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto a I)) (by exact fun I => Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto U I))

def frame (U : Film h a) (j : h.J) : h.B.Zone (core a) :=
  (U.still j).zone

theorem legal_frame : Legal (@frame r h) := by unfold frame; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun fun J_2 r_3 x_2 a_2 => Plot.app (Plot.app (Sub.legal_zone J_2) (Plot.app (Plot.app
                                                 (Hall.legal_room h J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) a_2)) (Plot.app (Plot.app (Plot.app
  (legal_still_fn J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r_2 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_3 J_2) (plot_id J_2)))) a_2)

theorem lo (U : Film h a) (j) : h.d.get a j ≤ U.frame j := (U.still j).lo
theorem hi (U : Film h a) (j) : U.frame j ≤ h.n.get a j := (U.still j).hi

theorem montage_zone (U : Film h a) :
    U.montage.zone = Zone.pi U.frame :=
  Sub.zone_pi (by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto a I)) (by exact fun I => Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto U I))

theorem byFrame {U V : Film h a} (e : ∀ j, U.frame j = V.frame j) : U = V := by
  apply Film.ext; funext j
  exact Sub.zone_injective (e j)

instance : Bot (Film h a) := ⟨⟨fun _ => ⊥,by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Sub.legal_bot J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)⟩⟩
instance : Top (Film h a) := ⟨⟨fun _ => ⊤,by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Sub.legal_top J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)⟩⟩
instance : Min (Film h a) :=
  ⟨fun U V => ⟨fun j => U.still j ⊓ V.still j,by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Plot.app
                                                   (legal_still_fn J) (legal_auto a J)) (legal_auto U J)) a_1)) (Plot.app (Plot.app (Plot.app (legal_still_fn J) (legal_auto a J)) (legal_auto V J)) a_1)⟩⟩

set_option maxRecDepth 100000 in
theorem legal_bot : Legal (fun a => (⊥ : Film h a)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                    exact fun (q1 : Probe) => have q29 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → (Reel.sig r).Wire) (q5 : Plot q4) =>
                                                                      have q13 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El h.J) (q9 : Plot q8) => have q10 := (Plot.app
                                                                      (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :); have q11 := (Plot.app (@Hall.legal_room r h q6) (Plot.app (Plot.asLegal q5 q6) q10) :); (Plot.app
                                                                      (@Sub.legal_bot r.G r.K h.B q6) (Plot.app q11 q9) :) :); have q14 := (@plot_fun q2 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4 i) x))
                                                                      (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i x => ⊥) q13 :); have q26 := (fun
                                                                      (q15 : NSA.Obj.El q2.obj) => fun (q16 : Probe) => have q23 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q16.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El h.J)
                                                                      (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Cable.instAllLegal r) (q4 q15) q17 :); have q22 := (Plot.app (Plot.app (@Hall.legal_room r h q17) q21) q20 :);
                                                                      (Plot.app (@Sub.legal_bot r.G r.K h.B q17) q22 :) :); (@plot_fun q16 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4 q15) x))
                                                                      (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i x => ⊥) q23 :) :); have q27 := (@plot_proof _ (fun
                                                                      (i : NSA.Obj.El q2.obj) => Legal (α := (j : NSA.Obj.El h.J) → Obj.Sub (Hall.room h (q4 i) j)) fun (x : NSA.Obj.El h.J) => ⊥) q26 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                      (Plot.app (@legal_mk r h q2) q5) q14) q26 q27 :) :); (@plot_fun q1 (fun i => (Reel.sig r).Wire) (fun i => Film h) (internalSpace Dyn) (Hall.filmSpace h) (fun i =>
                                                                                                                              instLawInternalSpaceDyn) (fun i => @instLawFilmSpace r h) (fun i a => ⊥) q29 :))
set_option maxRecDepth 100000 in
theorem legal_top : Legal (fun a => (⊤ : Film h a)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                    exact fun (q1 : Probe) => have q29 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → (Reel.sig r).Wire) (q5 : Plot q4) =>
                                                                      have q13 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El h.J) (q9 : Plot q8) => have q10 := (Plot.app
                                                                      (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :); have q11 := (Plot.app (@Hall.legal_room r h q6) (Plot.app (Plot.asLegal q5 q6) q10) :); (Plot.app
                                                                      (@Sub.legal_top r.G r.K h.B q6) (Plot.app q11 q9) :) :); have q14 := (@plot_fun q2 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4 i) x))
                                                                      (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i x => ⊤) q13 :); have q26 := (fun
                                                                      (q15 : NSA.Obj.El q2.obj) => fun (q16 : Probe) => have q23 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q16.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El h.J)
                                                                      (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Cable.instAllLegal r) (q4 q15) q17 :); have q22 := (Plot.app (Plot.app (@Hall.legal_room r h q17) q21) q20 :);
                                                                      (Plot.app (@Sub.legal_top r.G r.K h.B q17) q22 :) :); (@plot_fun q16 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4 q15) x))
                                                                      (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i x => ⊤) q23 :) :); have q27 := (@plot_proof _ (fun
                                                                      (i : NSA.Obj.El q2.obj) => Legal (α := (j : NSA.Obj.El h.J) → Obj.Sub (Hall.room h (q4 i) j)) fun (x : NSA.Obj.El h.J) => ⊤) q26 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                      (Plot.app (@legal_mk r h q2) q5) q14) q26 q27 :) :); (@plot_fun q1 (fun i => (Reel.sig r).Wire) (fun i => Film h) (internalSpace Dyn) (Hall.filmSpace h) (fun i =>
                                                                                                                              instLawInternalSpaceDyn) (fun i => @instLawFilmSpace r h) (fun i a => ⊤) q29 :))
set_option maxRecDepth 100000 in
theorem legal_inf : Legal (fun a (U V : Film h a) => U ⊓ V) := by (set_option backward.isDefEq.respectTransparency false in
                                                                            let q5 := (Reel.sig r).toKnobs
                                                                            let q11 := Hall.filmSpace h
                                                                            exact fun (q1 : Probe) => have q57 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → q5.Wire) (q6 : Plot q4) => have q55 := (fun
                                                                              (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : (j : NSA.Obj.El q7.obj) → Film h (q4 (ieval q8 j))) (q10 : Plot q9) => have q53 := (fun (q12 : Probe)
                                                                              (q13 : NSA.Obj.El (Arr q12.obj q7.obj)) (q14 : (j : NSA.Obj.El q12.obj) → Film h (q4 (ieval q8 (ieval q13 j)))) (q15 : Plot q14) => have q16 := (Plot.app
                                                                              (@legal_ieval_const q12.obj q7.obj q13 q12) (plot_id q12) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q12) q16 :); have q18 := (Plot.app
                                                                              (@legal_mk r h q12) (Plot.app (Plot.asLegal q6 q12) q17) :); have q32 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q12.obj))
                                                                              (q21 : NSA.Obj.El q19.obj → NSA.Obj.El h.J) (q22 : Plot q21) => have q23 := (Plot.app (@legal_ieval_const q19.obj q12.obj q20 q19) (plot_id q19) :);
                                                                              have q24 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q19) q23 :); have q25 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q19) q24 :);
                                                                              have q26 := (Plot.app (@Hall.legal_room r h q19) (Plot.app (Plot.asLegal q6 q19) q25) :); have q27 := (Plot.app (@Sub.legal_inf r.G r.K h.B q19)
                                                                              (Plot.app q26 q22) :); have q28 := (Plot.app (@legal_still_fn r h q19) (Plot.app (Plot.asLegal q6 q19) q25) :); have q29 := (Plot.app q28 (Plot.app
                                                                              (Plot.asLegal q10 q19) q24) :); have q30 := (Plot.app q28 (Plot.app (Plot.asLegal q15 q19) q23) :); (Plot.app (Plot.app q27 (Plot.app q29 q22))
                                                                              (Plot.app q30 q22) :) :); have q33 := (@plot_fun q12 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4 (ieval q8 (ieval q13 i))) x))
                                                                              (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j => (q9
                                                                              (ieval q13 i)).still j ⊓ (q14 i).still j) q32 :); have q51 : (∀ (q34 : NSA.Obj.El q12.obj) (q35 : Probe), Plot fun (i : NSA.Obj.El q35.obj)
                                                                                                                                  (j : NSA.Obj.El h.J) => (q9 (ieval q13 q34)).still j ⊓ (q14 q34).still j) := (fun
                                                                              (q34 : NSA.Obj.El q12.obj) => let q40 : (Cable r) := q4 (ieval q8 (ieval q13 q34)); (fun (q35 : Probe) => have q48 := (fun (q36 : Probe) (q37 : NSA.Obj.El
                                                                              (Arr q36.obj q35.obj)) (q38 : NSA.Obj.El q36.obj → NSA.Obj.El h.J) (q39 : Plot q38) => have q41 := (@legal_auto _ _ _ (@Cable.instAllLegal r) q40 q36 :);
                                                                              have q42 := (Plot.app (Plot.app (@Hall.legal_room r h q36) q41) q39 :); have q43 := (@legal_auto _ _ _ (@instAllLegal r h q40) (q9 (ieval q13 q34)) q36 :);
                                                                              have q44 := (Plot.app (Plot.app (@legal_still_fn r h q36) q41) q43 :); have q45 := (Plot.app (Plot.app (@Sub.legal_inf r.G r.K h.B q36) q42)
                                                                              (Plot.app q44 q39) :); have q46 := (@legal_auto _ _ _ (@instAllLegal r h q40) (q14 q34) q36 :); have q47 := (Plot.app (Plot.app
                                                                              (@legal_still_fn r h q36) q41) q46 :); (Plot.app q45 (Plot.app q47 q39) :) :); (@plot_fun q35 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h q40 x))
                                                                              (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j => (q9
                                                                              (ieval q13 q34)).still j ⊓ (q14 q34).still j) q48 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q18 q33) q51 (@plot_proof q12 _ q51) :) :); (@plot_fun q7
                                                                              (fun i => Film h (q4 (ieval q8 i))) (fun i x => Film h (q4 (ieval q8 i))) q11 q11 (fun i => instLawFilmSpace) (fun i x => instLawFilmSpace) (fun i V =>
                                                                              q9 i ⊓ V) q53 :) :); (@plot_fun q2 (fun i => Film h (q4 i)) (fun i x => Film h (q4 i) → Film h (q4 i)) q11 (Space.hom q11 q11) (fun i => instLawFilmSpace)
                                                                              (fun i x => instLawForallHom) (fun i U V => U ⊓ V) q55 :) :);
                                                                              (@plot_fun q1 (fun i => q5.Wire) (fun i x => Film h x → Film h x → Film h x) (internalSpace Dyn) (Space.hom q11 (Space.hom q11 q11)) (fun i =>
                                                                                 instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i a U V => U ⊓ V) q57 :))

@[simp] theorem still_bot (j) : (⊥ : Film h a).still j = ⊥ := rfl
@[simp] theorem still_top (j) : (⊤ : Film h a).still j = ⊤ := rfl

@[simp] theorem still_inf (U V : Film h a) (j) :
    (U ⊓ V).still j = U.still j ⊓ V.still j := rfl

@[simp] theorem frame_bot (j) : (⊥ : Film h a).frame j = h.d.get a j := rfl
@[simp] theorem frame_top (j) : (⊤ : Film h a).frame j = h.n.get a j := rfl
@[simp] theorem frame_inf (U V : Film h a) (j) :
    (U ⊓ V).frame j = U.frame j ⊓ V.frame j := rfl

@[simp] theorem montage_bot : (⊥ : Film h a).montage = ⊥ := Sub.pi_bot
@[simp] theorem montage_top : (⊤ : Film h a).montage = ⊤ := Sub.pi_top (by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto a I))
@[simp] theorem montage_inf (U V : Film h a) :
    (U ⊓ V).montage = U.montage ⊓ V.montage :=
  Sub.pi_inf (by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto a I)) (by exact fun I => Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto U I))
    (by exact fun I => Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto V I))

def image (U : Film h a) (f : r.sig.Arr a b) : Film h b :=
  ⟨fun j => (h.step f j).image (U.still j),by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (Plot.app
                                                (Hall.legal_room h J) (legal_auto b J)) a_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hall.legal_step h J) (legal_auto a J)) (legal_auto b J)) (legal_auto f J)) a_1)) (Plot.app (Plot.app
    (Plot.app (legal_still_fn J) (legal_auto a J)) (legal_auto U J)) a_1)⟩

def pre (V : Film h b) (f : r.sig.Arr a b) : Film h a :=
  ⟨fun j => (h.step f j).preimage (V.still j),by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (Plot.app
                                                   (Hall.legal_room h J) (legal_auto b J)) a_1)) (Plot.app (Plot.app (Plot.app (Plot.app (Hall.legal_step h J) (legal_auto a J)) (legal_auto b J)) (legal_auto f J)) a_1)) (Plot.app (Plot.app
    (Plot.app (legal_still_fn J) (legal_auto b J)) (legal_auto V J)) a_1)⟩

def ker (U : Film h a) (f : r.sig.Arr a b) : Film h a :=
  U ⊓ pre ⊥ f

def prod (U : Film h a) (V : Film h b) : Film h (Knobs.prod a b) :=
  U.pre (Knobs.fst _ _) ⊓ V.pre (Knobs.snd _ _)

set_option maxRecDepth 100000 in
theorem legal_image : Legal (@image r h) := by unfold image; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q5 := (Reel.sig r).toKnobs
                                                                       let q19 := internalSpace Dyn
                                                                       have q86 := fun {q65 : q5.Wire} {q66 : q5.Wire} (q67 : Film h q65) (q68 : q5.Arr q65 q66) (q69 : Probe) => have q80 := (@instAllLegalSubtype _ _ _
                                                                         (Knobs.allArr r.K.toKnobs q65.w q66.w) (fun x => x ∈ taking q65 q66) :); have q84 := (fun (q70 : Probe) (q71 : NSA.Obj.El (Arr q70.obj q69.obj))
                                                                         (q72 : NSA.Obj.El q70.obj → NSA.Obj.El h.J) (q73 : Plot q72) => have q74 := (@legal_auto _ _ _ (@Cable.instAllLegal r) q65 q70 :); have q75 := (Plot.app (Plot.app
                                                                         (@Hall.legal_room r h q70) q74) q73 :); have q76 := (@legal_auto _ _ _ (@Cable.instAllLegal r) q66 q70 :); have q77 := (Plot.app (Plot.app
                                                                         (@Hall.legal_room r h q70) q76) q73 :); have q78 := (Plot.app (Plot.app (@Hom.legal_image r.G r.K h.B q70) q75) q77 :); have q79 := (Plot.app (Plot.app
                                                                         (@Hall.legal_step r h q70) q74) q76 :); have q81 := (Plot.app (Plot.app q79 (@legal_auto _ _ _ q80 q68 q70)) q73 :); have q82 := (@legal_auto _ _ _
                                                                         (@instAllLegal r h q65) q67 q70 :); have q83 := (Plot.app (Plot.app (@legal_still_fn r h q70) q74) q82 :); (Plot.app (Plot.app q78 q81) (Plot.app q83 q73) :) :);
                                                                         (@plot_fun q69 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h q66 x)) q19 h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x =>
                                                                            Sub.instLawZoneSpace) (fun i j => Hom.image (Hall.step h q68 j) (q67.still j)) q84 :)
                                                                       let q91 := Space.hom (Hall.filmSpace h) (Space.hom q19 (Hall.filmSpace h))
                                                                       exact fun (q1 : Probe) => have q93 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → q5.Wire) (q6 : Plot q4) => have q90 := (fun
                                                                         (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → q5.Wire) (q10 : Plot q9) => have q88 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                         (Arr q11.obj q7.obj)) (q13 : (j : NSA.Obj.El q11.obj) → Film h (q4 (ieval q8 (ieval q12 j)))) (q14 : Plot q13) => have q64 := (fun (q15 : Probe) (q16 : NSA.Obj.El
                                                                         (Arr q15.obj q11.obj)) (q17 : (j : NSA.Obj.El q15.obj) → q5.Arr (q4 (ieval q8 (ieval q12 (ieval q16 j)))) (q9 (ieval q12 (ieval q16 j)))) (q18 : Plot q17) =>
                                                                         have q20 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q21 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q15) q20 :);
                                                                         have q22 := (Plot.app (@legal_mk r h q15) (Plot.app (Plot.asLegal q10 q15) q21) :); have q40 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q15.obj))
                                                                         (q25 : NSA.Obj.El q23.obj → NSA.Obj.El h.J) (q26 : Plot q25) => have q27 := (Plot.app (@legal_ieval_const q23.obj q15.obj q24 q23) (plot_id q23) :);
                                                                         have q28 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q23) q27 :); have q29 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q23) q28 :);
                                                                         have q30 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q23) q29 :); have q31 := (Plot.app (@Hall.legal_room r h q23) (Plot.app (Plot.asLegal q6 q23) q30) :);
                                                                         have q32 := (Plot.app (@Hom.legal_image r.G r.K h.B q23) (Plot.app q31 q26) :); have q33 := (Plot.app (@Hall.legal_room r h q23) (Plot.app
                                                                         (Plot.asLegal q10 q23) q29) :); have q34 := (Plot.app (@Hall.legal_step r h q23) (Plot.app (Plot.asLegal q6 q23) q30) :); have q35 := (Plot.app q34 (Plot.app
                                                                         (Plot.asLegal q10 q23) q29) :); have q36 := (Plot.app q35 (Plot.app (Plot.asLegal q18 q23) q27) :); have q37 := (Plot.app (Plot.app q32 (Plot.app q33 q26))
                                                                         (Plot.app q36 q26) :); have q38 := (Plot.app (@legal_still_fn r h q23) (Plot.app (Plot.asLegal q6 q23) q30) :); have q39 := (Plot.app q38 (Plot.app
                                                                         (Plot.asLegal q14 q23) q28) :); (Plot.app q37 (Plot.app q39 q26) :) :); have q41 := (@plot_fun q15 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q9
                                                                         (ieval q12 (ieval q16 i))) x)) q19 h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j => Hom.image (Hall.step h
                                                                         (q17 i) j) ((q13 (ieval q16 i)).still j)) q40 :); have q62 : (∀ (q42 : NSA.Obj.El q15.obj) (q43 : Probe), Plot fun (i : NSA.Obj.El q43.obj) (j : NSA.Obj.El h.J) =>
                                                                                                                             Hom.image (Hall.step h (q17 q42) j) ((q13 (ieval q16 q42)).still j)) := (fun (q42 : NSA.Obj.El q15.obj) =>
                                                                         let q48 := (ieval q12 (ieval q16 q42) :); (fun (q43 : Probe) => have q59 := (fun (q44 : Probe) (q45 : NSA.Obj.El (Arr q44.obj q43.obj))
                                                                         (q46 : NSA.Obj.El q44.obj → NSA.Obj.El h.J) (q47 : Plot q46) => have q49 := (@legal_auto _ _ _ (@Cable.instAllLegal r) (q4 (ieval q8 q48)) q44 :);
                                                                         have q50 := (Plot.app (Plot.app (@Hall.legal_room r h q44) q49) q47 :); have q51 := (@legal_auto _ _ _ (@Cable.instAllLegal r) (q9 q48) q44 :); have q52 := (Plot.app
                                                                         (Plot.app (@Hall.legal_room r h q44) q51) q47 :); have q53 := (Plot.app (Plot.app (@Hom.legal_image r.G r.K h.B q44) q50) q52 :); have q54 := (Plot.app (Plot.app
                                                                         (@Hall.legal_step r h q44) q49) q51 :); have q55 := (@legal_auto _ _ _ (@instAllLegalSubtype _ q19 _ (@Knobs.allArr _ _ _) _) (q17 q42) q44 :);
                                                                         have q56 := (@legal_auto _ _ _ (@instAllLegal r h (q4 (ieval q8 q48))) (q13 (ieval q16 q42)) q44 :); have q57 := (Plot.app (Plot.app
                                                                         (@legal_still_fn r h q44) q49) q56 :); (Plot.app (Plot.app q53 (Plot.app (Plot.app q54 q55) q47)) (Plot.app q57 q47) :) :); (@plot_fun q43 (fun i => NSA.Obj.El h.J)
                                                                         (fun i x => Obj.Sub (Hall.room h (q9 q48) x)) q19 h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j => Hom.image
                                                                         (Hall.step h (q17 q42) j) ((q13 (ieval q16 q42)).still j)) q59 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q22 q41) q62 (@plot_proof q15 _ q62) :) :);
                                                                         (@plot_fun q11 (fun i => q5.Arr (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) (fun i x => Film h (q9 (ieval q12 i))) q19 (Hall.filmSpace h) (fun i =>
                                                                         instLawSubtype fun x => x ∈ taking (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i))) (fun i x => instLawFilmSpace) (fun i f =>
                                                                         { still := fun j => Hom.image (Hall.step h f j) ((q13 i).still j), legal_still := q86 (q13 i) f }) q64 :) :); (@plot_fun q7 (fun i => Film h (q4 (ieval q8 i)))
                                                                         (fun i x => q5.Arr (q4 (ieval q8 i)) (q9 i) → Film h (q9 i)) (Hall.filmSpace h) (Space.hom q19 (Hall.filmSpace h)) (fun i => instLawFilmSpace) (fun i x =>
                                                                         instLawForallHom) (fun i U f => { still := fun j => Hom.image (Hall.step h f j) (U.still j), legal_still := q86 U f }) q88 :) :); (@plot_fun q2 (fun i => q5.Wire)
                                                                         (fun i x => Film h (q4 i) → q5.Arr (q4 i) x → Film h x) (internalSpace Dyn) q91 (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {b} U f =>
                                                                         { still := fun j => Hom.image (Hall.step h f j) (U.still j), legal_still := q86 U f }) q90 :) :);
                                                                         (@plot_fun q1 (fun i => q5.Wire) (fun i x => {b : q5.Wire} → Film h x → q5.Arr x b → Film h b) (internalSpace Dyn) (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) q91)
                                                                            (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {a b} U f =>
                                                                            { still := fun j => Hom.image (Hall.step h f j) (U.still j), legal_still := q86 U f }) q93 :))
set_option maxRecDepth 100000 in
theorem legal_pre : Legal (@pre r h) := by unfold pre; (set_option backward.isDefEq.respectTransparency false in
                                                                 let q5 := (Reel.sig r).toKnobs
                                                                 let q19 := internalSpace Dyn
                                                                 have q88 := fun {q66 : q5.Wire} {q67 : q5.Wire} (q68 : Film h q67) (q69 : q5.Arr q66 q67) (q70 : Probe) => have q81 := (@instAllLegalSubtype _ _ _
                                                                   (Knobs.allArr r.K.toKnobs q66.w q67.w) (fun x => x ∈ taking q66 q67) :); have q86 := (fun (q71 : Probe) (q72 : NSA.Obj.El (Arr q71.obj q70.obj))
                                                                   (q73 : NSA.Obj.El q71.obj → NSA.Obj.El h.J) (q74 : Plot q73) => have q75 := (@legal_auto _ _ _ (@Cable.instAllLegal r) q66 q71 :); have q76 := (Plot.app (Plot.app
                                                                   (@Hall.legal_room r h q71) q75) q74 :); have q77 := (Plot.app (@Hom.legal_preimage r.G r.K h.B q71) q76 :); have q78 := (@legal_auto _ _ _
                                                                   (@Cable.instAllLegal r) q67 q71 :); have q79 := (Plot.app (Plot.app (@Hall.legal_room r h q71) q78) q74 :); have q80 := (Plot.app (Plot.app
                                                                   (@Hall.legal_step r h q71) q75) q78 :); have q82 := (Plot.app (Plot.app q80 (@legal_auto _ _ _ q81 q69 q71)) q74 :); have q83 := (@legal_auto _ _ _
                                                                   (@instAllLegal r h q67) q68 q71 :); have q84 := (Plot.app (Plot.app (@legal_still_fn r h q71) q78) q83 :); (Plot.app (Plot.app (Plot.app q77 q79) q82)
                                                                   (Plot.app q84 q74) :) :); (@plot_fun q70 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h q66 x)) q19 h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J)
                                                                                                (fun i x => Sub.instLawZoneSpace) (fun i j => Hom.preimage (Hall.step h q69 j) (q68.still j)) q86 :)
                                                                 let q93 := Space.hom (Hall.filmSpace h) (Space.hom q19 (Hall.filmSpace h))
                                                                 exact fun (q1 : Probe) => have q95 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → q5.Wire) (q6 : Plot q4) => have q92 := (fun
                                                                   (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → q5.Wire) (q10 : Plot q9) => have q90 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                   (Arr q11.obj q7.obj)) (q13 : (j : NSA.Obj.El q11.obj) → Film h (q9 (ieval q12 j))) (q14 : Plot q13) => have q65 := (fun (q15 : Probe) (q16 : NSA.Obj.El
                                                                   (Arr q15.obj q11.obj)) (q17 : (j : NSA.Obj.El q15.obj) → q5.Arr (q4 (ieval q8 (ieval q12 (ieval q16 j)))) (q9 (ieval q12 (ieval q16 j)))) (q18 : Plot q17) =>
                                                                   have q20 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q21 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q15) q20 :);
                                                                   have q22 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q15) q21 :); have q23 := (Plot.app (@legal_mk r h q15) (Plot.app (Plot.asLegal q6 q15) q22) :); have q41 := (fun
                                                                   (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q15.obj)) (q26 : NSA.Obj.El q24.obj → NSA.Obj.El h.J) (q27 : Plot q26) => have q28 := (Plot.app
                                                                   (@legal_ieval_const q24.obj q15.obj q25 q24) (plot_id q24) :); have q29 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q24) q28 :); have q30 := (Plot.app
                                                                   (@legal_ieval_const q11.obj q7.obj q12 q24) q29 :); have q31 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q24) q30 :); have q32 := (Plot.app (@Hall.legal_room r h q24)
                                                                   (Plot.app (Plot.asLegal q6 q24) q31) :); have q33 := (Plot.app (@Hom.legal_preimage r.G r.K h.B q24) (Plot.app q32 q27) :); have q34 := (Plot.app (@Hall.legal_room r h q24)
                                                                   (Plot.app (Plot.asLegal q10 q24) q30) :); have q35 := (Plot.app (@Hall.legal_step r h q24) (Plot.app (Plot.asLegal q6 q24) q31) :); have q36 := (Plot.app q35 (Plot.app
                                                                   (Plot.asLegal q10 q24) q30) :); have q37 := (Plot.app q36 (Plot.app (Plot.asLegal q18 q24) q28) :); have q38 := (Plot.app (Plot.app q33 (Plot.app q34 q27))
                                                                   (Plot.app q37 q27) :); have q39 := (Plot.app (@legal_still_fn r h q24) (Plot.app (Plot.asLegal q10 q24) q30) :); have q40 := (Plot.app q39 (Plot.app
                                                                   (Plot.asLegal q14 q24) q29) :); (Plot.app q38 (Plot.app q40 q27) :) :); have q42 := (@plot_fun q15 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4 (ieval q8
                                                                   (ieval q12 (ieval q16 i)))) x)) q19 h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j => Hom.preimage (Hall.step h (q17 i) j)
                                                                   ((q13 (ieval q16 i)).still j)) q41 :); have q63 : (∀ (q43 : NSA.Obj.El q15.obj) (q44 : Probe), Plot fun (i : NSA.Obj.El q44.obj) (j : NSA.Obj.El h.J) => Hom.preimage
                                                                                                            (Hall.step h (q17 q43) j) ((q13 (ieval q16 q43)).still j)) := (fun (q43 : NSA.Obj.El q15.obj) => let q49 := (ieval q12
                                                                   (ieval q16 q43) :); (fun (q44 : Probe) => have q60 := (fun (q45 : Probe) (q46 : NSA.Obj.El (Arr q45.obj q44.obj)) (q47 : NSA.Obj.El q45.obj → NSA.Obj.El h.J)
                                                                   (q48 : Plot q47) => have q50 := (@legal_auto _ _ _ (@Cable.instAllLegal r) (q4 (ieval q8 q49)) q45 :); have q51 := (Plot.app (Plot.app
                                                                   (@Hall.legal_room r h q45) q50) q48 :); have q52 := (Plot.app (@Hom.legal_preimage r.G r.K h.B q45) q51 :); have q53 := (@legal_auto _ _ _ (@Cable.instAllLegal r)
                                                                   (q9 q49) q45 :); have q54 := (Plot.app (Plot.app (@Hall.legal_room r h q45) q53) q48 :); have q55 := (Plot.app (Plot.app (@Hall.legal_step r h q45) q50) q53 :);
                                                                   have q56 := (@legal_auto _ _ _ (@instAllLegalSubtype _ q19 _ (@Knobs.allArr _ _ _) _) (q17 q43) q45 :); have q57 := (Plot.app (Plot.app q52 q54) (Plot.app
                                                                   (Plot.app q55 q56) q48) :); have q58 := (@legal_auto _ _ _ (@instAllLegal r h (q9 q49)) (q13 (ieval q16 q43)) q45 :); have q59 := (Plot.app (Plot.app
                                                                   (@legal_still_fn r h q45) q53) q58 :); (Plot.app q57 (Plot.app q59 q48) :) :); (@plot_fun q44 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4
                                                                   (ieval q8 q49)) x)) q19 h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j => Hom.preimage (Hall.step h (q17 q43) j) ((q13
                                                                   (ieval q16 q43)).still j)) q60 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q23 q42) q63 (@plot_proof q15 _ q63) :) :); (@plot_fun q11 (fun i => q5.Arr (q4 (ieval q8
                                                                   (ieval q12 i))) (q9 (ieval q12 i))) (fun i x => Film h (q4 (ieval q8 (ieval q12 i)))) q19 (Hall.filmSpace h) (fun i => instLawSubtype fun x => x ∈ taking (q4 (ieval q8
                                                                   (ieval q12 i))) (q9 (ieval q12 i))) (fun i x => instLawFilmSpace) (fun i f =>
                                                                   { still := fun j => Hom.preimage (Hall.step h f j) ((q13 i).still j), legal_still := q88 (q13 i) f }) q65 :) :); (@plot_fun q7 (fun i => Film h (q9 i)) (fun i x => q5.Arr
                                                                   (q4 (ieval q8 i)) (q9 i) → Film h (q4 (ieval q8 i))) (Hall.filmSpace h) (Space.hom q19 (Hall.filmSpace h)) (fun i => instLawFilmSpace) (fun i x => instLawForallHom)
                                                                   (fun i V f => { still := fun j => Hom.preimage (Hall.step h f j) (V.still j), legal_still := q88 V f }) q90 :) :); (@plot_fun q2 (fun i => q5.Wire) (fun i x =>
                                                                   Film h x → q5.Arr (q4 i) x → Film h (q4 i)) (internalSpace Dyn) q93 (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {b} V f =>
                                                                   { still := fun j => Hom.preimage (Hall.step h f j) (V.still j), legal_still := q88 V f }) q92 :) :);
                                                                   (@plot_fun q1 (fun i => q5.Wire) (fun i x => {b : q5.Wire} → Film h b → q5.Arr x b → Film h x) (internalSpace Dyn) (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) q93)
                                                                      (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {a b} V f =>
                                                                      { still := fun j => Hom.preimage (Hall.step h f j) (V.still j), legal_still := q88 V f }) q95 :))
theorem legal_ker : Legal (@ker r h) := by unfold ker; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun fun J_2 r_3 x_2 a_2 => plot_fun fun J_3 r_4 x_3 a_3 => Plot.app (Plot.app (Plot.app (legal_inf J_3)
                                             (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app
                                             (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pre J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
  (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
  (plot_id J_3))))) (Plot.app (legal_bot J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) a_3)
theorem legal_prod : Legal (@prod r h) := by unfold prod; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun fun J_2 r_3 x_2 a_2 => plot_fun fun J_3 r_4 x_3 a_3 => Plot.app (Plot.app (Plot.app (legal_inf J_3)
                                               (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                                               (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app
                                               (Plot.app (Plot.app (Plot.app (legal_pre J_3) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app
                                               (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3)
                                               (plot_id J_3)))))) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app
                                               (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Knobs.Coherent.legal_fst J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app
                                               (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3)
                                               (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_pre J_3) (Plot.app (Plot.app (Knobs.Coherent.legal_prod J_3) (Plot.app
  (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
  (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))) a_3) (Plot.app (Plot.app (Knobs.Coherent.legal_snd J_3)
  (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3)
  (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))))

section
variable (U : Film h a) (V : Film h b) (f : r.sig.Arr a b) (j : h.J)

@[simp] theorem still_image : (U.image f).still j = (h.step f j).image (U.still j) := rfl
@[simp] theorem still_pre : (V.pre f).still j = (h.step f j).preimage (V.still j) := rfl
@[simp] theorem still_ker : (U.ker f).still j = U.still j ⊓ (h.step f j).ker := rfl

@[simp] theorem montage_image :
    (U.image f).montage = (h.shift f).image U.montage :=
  (Hom.image_block_pi (by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto a I)) (by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto b I))
     (by exact fun I => Plot.app (Plot.app (Plot.app (Hall.legal_step h I) (legal_auto a I)) (legal_auto b I)) (legal_auto f I)) (by exact fun I => Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto U I))).symm

@[simp] theorem montage_pre :
    (V.pre f).montage = (h.shift f).preimage V.montage :=
  (Hom.preimage_block_pi (by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto a I)) (by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto b I))
     (by exact fun I => Plot.app (Plot.app (Plot.app (Hall.legal_step h I) (legal_auto a I)) (legal_auto b I)) (legal_auto f I)) (by exact fun I => Plot.app (Plot.app (legal_still_fn I) (legal_auto b I)) (legal_auto V I))).symm

@[simp] theorem montage_ker :
    (U.ker f).montage = U.montage ⊓ (h.shift f).ker := by
  rw [ker,montage_inf,montage_pre,montage_bot]
  rfl

@[simp] theorem montage_prod :
    (U.prod V).montage =
      (h.shift (Knobs.fst a b)).preimage U.montage ⊓
      (h.shift (Knobs.snd a b)).preimage V.montage := by
  simp [prod]

@[simp] theorem frame_image :
    (U.image f).frame j = (U.frame j).image (up f) ⊔ h.d.get b j :=
  (h.desc f j).zone_image (U.still j)

@[simp] theorem frame_pre :
    (V.pre f).frame j = (h.n.get a j).whereIn (up f) (V.frame j) :=
  (h.desc f j).zone_preimage (V.still j)

@[simp] theorem frame_ker :
    (U.ker f).frame j = (U.frame j).whereIn (up f) (h.d.get b j) := by
  ext
  rw [ker, frame_inf, frame_pre, frame_bot]
  simp
  exact fun hx _ => U.hi j hx

@[simp] theorem frame_prod :
    (U.prod V).frame j = (U.frame j).prod (V.frame j) := by
  rw [prod, frame_inf, frame_pre, frame_pre, h.n.prod]
  change (((h.n.get a j).prod (h.n.get b j)).whereIn (Knobs.fst _ _) _ ⊓
          ((h.n.get a j).prod (h.n.get b j)).whereIn (Knobs.snd _ _) _) = _
  ext
  simp
  exact ⟨fun p => ⟨p.1.2,p.2.2⟩, fun ⟨hu,hv⟩ =>
    let hn := And.intro (U.hi j hu) (V.hi j hv)
    ⟨⟨hn,hu⟩,⟨hn,hv⟩⟩⟩

end

end Film
