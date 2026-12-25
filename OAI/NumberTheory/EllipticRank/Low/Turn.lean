-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Steady
public import OAI.NumberTheory.EllipticRank.Low.Admit
public import OAI.NumberTheory.RankCircuits.HX.RollPi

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

variable {t : Tune r.G r.L}

variable [h.B.Rolls] {q : Hot h.B}

namespace Film
def roll (U : Film h a) (X : r.G.R) : Film h a :=
  ⟨fun j => (U.still j).roll X,by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_roll J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Plot.app (legal_still_fn J)
                                    (legal_auto a J)) (legal_auto U J)) a_1)) (legal_auto X J)⟩

def back (U : Film h a) (X : r.G.R) : Film h a :=
  ⟨fun j => (U.still j).back X,by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Sub.legal_back J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Plot.app (legal_still_fn J)
                                    (legal_auto a J)) (legal_auto U J)) a_1)) (legal_auto X J)⟩

set_option maxRecDepth 100000 in
theorem legal_roll : Legal (fun a => @roll r h a _) := by unfold roll; (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1
                                                                                 let q5 := (Reel.sig r).toKnobs
                                                                                 let q15 := Space.witness (internalSpace Dyn)
                                                                                 have q69 := fun {q52 : q5.Wire} [q53 : Rolls h.B] (q54 : Film h q52) (q55 : Scale.R r.G) (q56 : Probe) => have q67 := (fun (q57 : Probe) (q58 : NSA.Obj.El
                                                                                   (Arr q57.obj q56.obj)) (q59 : NSA.Obj.El q57.obj → NSA.Obj.El h.J) (q60 : Plot q59) => have q61 := (@legal_auto _ _ _ (@Cable.instAllLegal r) q52 q57 :);
                                                                                   have q62 := (Plot.app (Plot.app (@Hall.legal_room r h q57) q61) q60 :); have q63 := (Plot.app (@Sub.legal_roll r.G r.K h.B q53 q57) q62 :);
                                                                                   have q64 := (@legal_auto _ _ _ (@instAllLegal r h q52) q54 q57 :); have q65 := (Plot.app (Plot.app (@legal_still_fn r h q57) q61) q64 :);
                                                                                   have q66 := (@legal_auto _ _ _ (Scale.instAllLegalR r.G) q55 q57 :); (Plot.app (Plot.app q63 (Plot.app q65 q60)) q66 :) :);
                                                                                   (@plot_fun q56 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h q52 x)) (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J)
                                                                                      (fun i x => Sub.instLawZoneSpace) (fun i j => Sub.roll (q54.still j) q55) q67 :)
                                                                                 exact fun (q1 : Probe) => have q73 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → q5.Wire) (q6 : Plot q4) =>
                                                                                   have q71 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : (j : NSA.Obj.El q7.obj) → Film h (q4 (ieval q8 j))) (q10 : Plot q9) =>
                                                                                   have q51 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Scale.R r.G) (q14 : Plot q13) => have q16 := (Plot.app
                                                                                   (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :); have q18 := (Plot.app
                                                                                   (@legal_mk r h q11) (Plot.app (Plot.asLegal q6 q11) q17) :); have q31 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q11.obj))
                                                                                   (q21 : NSA.Obj.El q19.obj → NSA.Obj.El h.J) (q22 : Plot q21) => have q23 := (Plot.app (@legal_ieval_const q19.obj q11.obj q20 q19) (plot_id q19) :);
                                                                                   have q24 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q19) q23 :); have q25 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q19) q24 :);
                                                                                   have q26 := (Plot.app (@Hall.legal_room r h q19) (Plot.app (Plot.asLegal q6 q19) q25) :); have q27 := (Plot.app (@Sub.legal_roll r.G r.K h.B qi1 q19)
                                                                                   (Plot.app q26 q22) :); have q28 := (Plot.app (@legal_still_fn r h q19) (Plot.app (Plot.asLegal q6 q19) q25) :); have q29 := (Plot.app q28 (Plot.app
                                                                                   (Plot.asLegal q10 q19) q24) :); (Plot.app (Plot.app q27 (Plot.app q29 q22)) (Plot.app (Plot.asLegal q14 q19) q23) :) :); have q32 := (@plot_fun q11 (fun i =>
                                                                                   NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4 (ieval q8 (ieval q12 i))) x)) (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J)
                                                                                   (fun i x => Sub.instLawZoneSpace) (fun i j => Sub.roll ((q9 (ieval q12 i)).still j) (q13 i)) q31 :);
                                                                                   have q49 : (∀ (q33 : NSA.Obj.El q11.obj) (q34 : Probe), Plot fun (i : NSA.Obj.El q34.obj) (j : NSA.Obj.El h.J) => Sub.roll ((q9 (ieval q12 q33)).still j)
                                                                                     (q13 q33)) := (fun (q33 : NSA.Obj.El q11.obj) => let q39 : (Cable r) := q4 (ieval q8 (ieval q12 q33)); (fun (q34 : Probe) => have q46 := (fun (q35 : Probe)
                                                                                   (q36 : NSA.Obj.El (Arr q35.obj q34.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El h.J) (q38 : Plot q37) => have q40 := (@legal_auto _ _ _
                                                                                   (@Cable.instAllLegal r) q39 q35 :); have q41 := (Plot.app (Plot.app (@Hall.legal_room r h q35) q40) q38 :); have q42 := (Plot.app
                                                                                   (@Sub.legal_roll r.G r.K h.B qi1 q35) q41 :); have q43 := (@legal_auto _ _ _ (@instAllLegal r h q39) (q9 (ieval q12 q33)) q35 :); have q44 := (Plot.app
                                                                                   (Plot.app (@legal_still_fn r h q35) q40) q43 :); have q45 := (@legal_auto _ _ _ (Scale.instAllLegalR r.G) (q13 q33) q35 :); (Plot.app (Plot.app q42
                                                                                   (Plot.app q44 q38)) q45 :) :); (@plot_fun q34 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h q39 x)) (internalSpace Dyn) h.B.zoneSpace (fun i =>
                                                                                   instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j => Sub.roll ((q9 (ieval q12 q33)).still j) (q13 q33)) q46 :) :) :);
                                                                                   (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q18 q32) q49 (@plot_proof q11 _ q49) :) :); (@plot_fun q7 (fun i => Scale.R r.G) (fun i x => Film h (q4
                                                                                   (ieval q8 i))) q15 (Hall.filmSpace h) (fun i => Scale.instLawRWitnessInternalSpaceDyn r.G) (fun i x => instLawFilmSpace) (fun i X =>
                                                                                   { still := fun j => Sub.roll ((q9 i).still j) X, legal_still := q69 (q9 i) X }) q51 :) :); (@plot_fun q2 (fun i => Film h (q4 i)) (fun i x =>
                                                                                   Scale.R r.G → Film h (q4 i)) (Hall.filmSpace h) (Space.hom q15 (Hall.filmSpace h)) (fun i => instLawFilmSpace) (fun i x => instLawForallHom) (fun i U X =>
                                                                                   { still := fun j => Sub.roll (U.still j) X, legal_still := q69 U X }) q71 :) :);
                                                                                   (@plot_fun q1 (fun i => q5.Wire) (fun i x => Film h x → Scale.R r.G → Film h x) (internalSpace Dyn) (Space.hom (Hall.filmSpace h) (Space.hom q15
                                                                                      (Hall.filmSpace h))) (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i a U X =>
                                                                                      { still := fun j => Sub.roll (U.still j) X, legal_still := q69 U X }) q73 :))
set_option maxRecDepth 100000 in
theorem legal_back : Legal (fun a => @back r h a _) := by unfold back; (set_option backward.isDefEq.respectTransparency false in
                                                                                 rename_i qi1
                                                                                 let q5 := (Reel.sig r).toKnobs
                                                                                 let q15 := Space.witness (internalSpace Dyn)
                                                                                 have q69 := fun {q52 : q5.Wire} [q53 : Rolls h.B] (q54 : Film h q52) (q55 : Scale.R r.G) (q56 : Probe) => have q67 := (fun (q57 : Probe) (q58 : NSA.Obj.El
                                                                                   (Arr q57.obj q56.obj)) (q59 : NSA.Obj.El q57.obj → NSA.Obj.El h.J) (q60 : Plot q59) => have q61 := (@legal_auto _ _ _ (@Cable.instAllLegal r) q52 q57 :);
                                                                                   have q62 := (Plot.app (Plot.app (@Hall.legal_room r h q57) q61) q60 :); have q63 := (Plot.app (@Sub.legal_back r.G r.K h.B q53 q57) q62 :);
                                                                                   have q64 := (@legal_auto _ _ _ (@instAllLegal r h q52) q54 q57 :); have q65 := (Plot.app (Plot.app (@legal_still_fn r h q57) q61) q64 :);
                                                                                   have q66 := (@legal_auto _ _ _ (Scale.instAllLegalR r.G) q55 q57 :); (Plot.app (Plot.app q63 (Plot.app q65 q60)) q66 :) :);
                                                                                   (@plot_fun q56 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h q52 x)) (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J)
                                                                                      (fun i x => Sub.instLawZoneSpace) (fun i j => Sub.back (q54.still j) q55) q67 :)
                                                                                 exact fun (q1 : Probe) => have q73 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → q5.Wire) (q6 : Plot q4) =>
                                                                                   have q71 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : (j : NSA.Obj.El q7.obj) → Film h (q4 (ieval q8 j))) (q10 : Plot q9) =>
                                                                                   have q51 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Scale.R r.G) (q14 : Plot q13) => have q16 := (Plot.app
                                                                                   (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :); have q18 := (Plot.app
                                                                                   (@legal_mk r h q11) (Plot.app (Plot.asLegal q6 q11) q17) :); have q31 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q11.obj))
                                                                                   (q21 : NSA.Obj.El q19.obj → NSA.Obj.El h.J) (q22 : Plot q21) => have q23 := (Plot.app (@legal_ieval_const q19.obj q11.obj q20 q19) (plot_id q19) :);
                                                                                   have q24 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q19) q23 :); have q25 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q19) q24 :);
                                                                                   have q26 := (Plot.app (@Hall.legal_room r h q19) (Plot.app (Plot.asLegal q6 q19) q25) :); have q27 := (Plot.app (@Sub.legal_back r.G r.K h.B qi1 q19)
                                                                                   (Plot.app q26 q22) :); have q28 := (Plot.app (@legal_still_fn r h q19) (Plot.app (Plot.asLegal q6 q19) q25) :); have q29 := (Plot.app q28 (Plot.app
                                                                                   (Plot.asLegal q10 q19) q24) :); (Plot.app (Plot.app q27 (Plot.app q29 q22)) (Plot.app (Plot.asLegal q14 q19) q23) :) :); have q32 := (@plot_fun q11 (fun i =>
                                                                                   NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4 (ieval q8 (ieval q12 i))) x)) (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn h.J)
                                                                                   (fun i x => Sub.instLawZoneSpace) (fun i j => Sub.back ((q9 (ieval q12 i)).still j) (q13 i)) q31 :);
                                                                                   have q49 : (∀ (q33 : NSA.Obj.El q11.obj) (q34 : Probe), Plot fun (i : NSA.Obj.El q34.obj) (j : NSA.Obj.El h.J) => Sub.back ((q9 (ieval q12 q33)).still j)
                                                                                     (q13 q33)) := (fun (q33 : NSA.Obj.El q11.obj) => let q39 : (Cable r) := q4 (ieval q8 (ieval q12 q33)); (fun (q34 : Probe) => have q46 := (fun (q35 : Probe)
                                                                                   (q36 : NSA.Obj.El (Arr q35.obj q34.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El h.J) (q38 : Plot q37) => have q40 := (@legal_auto _ _ _
                                                                                   (@Cable.instAllLegal r) q39 q35 :); have q41 := (Plot.app (Plot.app (@Hall.legal_room r h q35) q40) q38 :); have q42 := (Plot.app
                                                                                   (@Sub.legal_back r.G r.K h.B qi1 q35) q41 :); have q43 := (@legal_auto _ _ _ (@instAllLegal r h q39) (q9 (ieval q12 q33)) q35 :); have q44 := (Plot.app
                                                                                   (Plot.app (@legal_still_fn r h q35) q40) q43 :); have q45 := (@legal_auto _ _ _ (Scale.instAllLegalR r.G) (q13 q33) q35 :); (Plot.app (Plot.app q42
                                                                                   (Plot.app q44 q38)) q45 :) :); (@plot_fun q34 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h q39 x)) (internalSpace Dyn) h.B.zoneSpace (fun i =>
                                                                                   instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j => Sub.back ((q9 (ieval q12 q33)).still j) (q13 q33)) q46 :) :) :);
                                                                                   (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q18 q32) q49 (@plot_proof q11 _ q49) :) :); (@plot_fun q7 (fun i => Scale.R r.G) (fun i x => Film h (q4
                                                                                   (ieval q8 i))) q15 (Hall.filmSpace h) (fun i => Scale.instLawRWitnessInternalSpaceDyn r.G) (fun i x => instLawFilmSpace) (fun i X =>
                                                                                   { still := fun j => Sub.back ((q9 i).still j) X, legal_still := q69 (q9 i) X }) q51 :) :); (@plot_fun q2 (fun i => Film h (q4 i)) (fun i x =>
                                                                                   Scale.R r.G → Film h (q4 i)) (Hall.filmSpace h) (Space.hom q15 (Hall.filmSpace h)) (fun i => instLawFilmSpace) (fun i x => instLawForallHom) (fun i U X =>
                                                                                   { still := fun j => Sub.back (U.still j) X, legal_still := q69 U X }) q71 :) :);
                                                                                   (@plot_fun q1 (fun i => q5.Wire) (fun i x => Film h x → Scale.R r.G → Film h x) (internalSpace Dyn) (Space.hom (Hall.filmSpace h) (Space.hom q15
                                                                                      (Hall.filmSpace h))) (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i a U X =>
                                                                                      { still := fun j => Sub.back (U.still j) X, legal_still := q69 U X }) q73 :))

theorem frame_roll (U : Film h a) (X j) :
    (U.roll X).frame j = (U.frame j).roll X ⊔ h.d.get a j := rfl

theorem frame_inf_back (U V : Film h a) (X j) :
    (U ⊓ V.back X).frame j = (U.frame j).rollPre X (V.frame j) :=
  Sub.zone_inf_back (U.still j) (V.still j) X

@[simp] theorem montage_roll (U : Film h a) (X) :
    (U.roll X).montage = U.montage.roll X := (Sub.roll_pi (hF := by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto a I)) (hV := by exact fun I => Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto U I))
      (V := U.still) (t := X)).symm

@[simp] theorem montage_back (U : Film h a) (X) :
    (U.back X).montage = U.montage.back X := (Sub.back_pi (hF := by exact fun I => Plot.app (Hall.legal_room h I) (legal_auto a I)) (hV := by exact fun I => Plot.app (Plot.app (legal_still_fn I) (legal_auto a I)) (legal_auto U I))
      (V := U.still) (t := X)).symm

end Film

abbrev Hot.fire (q : Hot h.B) (t : Tune r.G r.L) [Sized h t] := (Hot.spool q).low t

variable [Sized h t]

def Hot.showFilm (q : Hot h.B) (t : Tune r.G r.L) [Sized h t] (U : Film h a) :
    (q.fire t).Zone a :=
  (Hot.spool q).project t U (q.dubs t U)

theorem Hot.screen (q : Hot h.B) (t : Tune r.G r.L) [Sized h t] (U : Film h a) :
    Screens U (q.showFilm t U) := (Hot.spool q).screens ..

theorem Hot.legal_showFilm : Legal (fun a => q.showFilm (a := a) t) := by
  unfold showFilm; exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (Plot.app (Plot.app (Spool.legal_project J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))) a_1)
    (plot_proof fun i => dubs q t (x_1 i))

def turn (u : (q.fire t).Zone a) (x : r.L.R) :=
  q.showFilm t ((Screens.exists_rep u).choose.roll (t.climb x))

def returnTo (u : (q.fire t).Zone a) (x : r.L.R) :=
  q.showFilm t ((Screens.exists_rep u).choose.back (t.climb x))

variable {o : Obs r.L}

abbrev run (p : (q.fire t).Pin o a) (x : r.L.R) : (q.fire t).Pin o a :=
  El.roll p (t.climb x)

theorem mem_turn (p : (q.fire t).Pin o a) (u : (q.fire t).Zone a) (x) :
    p ∈ₕ turn u x ↔ ∃ y, y ∈ₕ u ∧ run y x = p := by
  rw [turn,(q.screen t _).mem,Film.montage_roll,Sub.mem_roll]
  exact exists_congr fun y => and_congr ((Screens.exists_rep u).choose_spec.mem y).symm Iff.rfl

theorem mem_return (p : (q.fire t).Pin o a) (u : (q.fire t).Zone a) (x) :
    p ∈ₕ returnTo u x ↔ run p x ∈ₕ u := by
  rw [returnTo,(q.screen t _).mem,Film.montage_back,Sub.mem_back]
  exact ((Screens.exists_rep u).choose_spec.mem _).symm

variable [Steady h t]
variable {U : Film h a} {u : (q.fire t).Zone a} {X : r.G.R} {x : r.L.R}

theorem turns (e : Screens U u) (k : t.Fix X x) : Screens (U.roll X) (turn u x) := by
  refine (Screens.of_mem (U := U.roll (t.climb x)) (fun p => ?_)).change ?_
  · rw [mem_turn,Film.montage_roll,Sub.mem_roll]
    exact exists_congr fun y => and_congr (e.mem y) Iff.rfl
  · rw [Film.Same,Film.montage_roll,Film.montage_roll]
    exact ⟨roll_near _ (t.climb_fix _) k, roll_near _ k (t.climb_fix _)⟩

theorem returns (e : Screens U u) (k : t.Fix X x) : Screens (U.back X) (returnTo u x) := by
  refine (Screens.of_mem (U := U.back (t.climb x)) (fun p => ?_)).change ?_
  · rw [mem_return,Film.montage_back,Sub.mem_back]
    exact e.mem _
  · rw [Film.Same,Film.montage_back,Film.montage_back]
    exact ⟨back_near _ (t.climb_fix _) k, back_near _ k (t.climb_fix _)⟩

theorem legal_turn : Legal (fun a => turn (a := a) (q := q) (t := t)) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → (Hot.fire q t).Zone (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → Scale.R r.L), Plot x_2 → Plot fun i => turn (x_1 i) (x_2 i) from
    fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun fun J_2 r_3 x_2 a_2 => p4h J_2 (fun j => x (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a r_2) r_3) (fun j => x_1 (ieval r_3 j))
    (Plot.reindex a_1 r_3) x_2 a_2
  refine fun P A hA u hu x hx => (?_ : Plot fun i => turn (u i) (x i))
  obtain ⟨_,_,e⟩ := Screens.legal.mp hu.asLegal
  obtain ⟨_,_,k⟩ := t.legal_lift_fix hx.asLegal
  exact plot_iff_legal.mpr (Screens.legal.mpr ⟨_,by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Film.legal_roll J) (Plot.app (Plot.asLegal hA J) a)) (Plot.app
                                                       (‹Legal p4_4› J) a)) (Plot.app (‹Legal p4_6› J) a)),fun i => turns (e i) (k i)⟩)

theorem legal_return : Legal (fun a => returnTo (a := a) (q := q) (t := t)) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → (Reel.sig r).Wire), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → (Hot.fire q t).Zone (x i)), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I → Scale.R r.L), Plot x_2 → Plot fun i => returnTo (x_1 i)
    (x_2 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun fun J_2 r_3 x_2 a_2 => p4h J_2 (fun j => x (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a r_2) r_3) (fun j => x_1 (ieval r_3 j))
    (Plot.reindex a_1 r_3) x_2 a_2
  refine fun P A hA u hu x hx => (?_ : Plot fun i => returnTo (u i) (x i))
  obtain ⟨_,_,e⟩ := Screens.legal.mp hu.asLegal
  obtain ⟨_,_,k⟩ := t.legal_lift_fix hx.asLegal
  exact plot_iff_legal.mpr (Screens.legal.mpr ⟨_,by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Film.legal_back J) (Plot.app (Plot.asLegal hA J) a)) (Plot.app
                                                       (‹Legal p4_4› J) a)) (Plot.app (‹Legal p4_6› J) a)),fun i => returns (e i) (k i)⟩)

instance : (q.fire t).Rolls where
  run := run
  push := turn
  pull u x v := u ⊓ returnTo v x
  run_nonpos x _ l := El.roll_nonpos x (t.climb_nonpos l)
  run_run x _ _ l k := by
    unfold run; rw [t.climb_add]
    exact El.roll_roll x (t.climb_pos l) (t.climb_pos k)
  run_add _ _ _ := El.add_roll ..
  act_run f _ _ := (h.shift f).apply_roll ..
  run_mem p x u := by
    obtain ⟨_,e⟩ := Screens.exists_rep u
    rw [e.mem,e.mem]; exact Sub.roll_mem _ _
  mem_push p x u := mem_turn p u x
  mem_pull p x u v := by rw [Zone.mem_inf, mem_return]
  dim_pull x u v := by
    obtain ⟨_,e⟩ := Screens.exists_rep u; obtain ⟨_,k⟩ := Screens.exists_rep v
    rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq]
    apply ((turns e (t.climb_fix x)).leak k).eq (e.leak (returns k (t.climb_fix x)))
    rw [Film.montage_roll,Film.montage_back,Sub.leak_roll]
  legal_run o x := show Legal (fun a (p : (h.box a).El (t.zoom o)) => p.roll (t.climb x)) by exact fun I => plot_fun fun J r_1 x_1 a => plot_fun fun J_1 r_2 x_2 a_1 => Plot.app (Plot.app (El.legal_roll (Tune.climb t x) J_1) (Plot.app
                                                                                               (Hall.legal_box h J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1))))) a_1
  legal_push := legal_turn
  legal_pull := by exact fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun fun J_2 r_3 x_2 a_2 => plot_fun fun J_3 r_4 x_3 a_3 => Plot.app (Plot.app (Plot.app (Zone.legal_inf J_3) (Plot.app (Plot.asLegal a J_3)
                     (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
                     (legal_ieval_const r_4 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_return J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r_2 J_3) (Plot.app (legal_ieval_const r_3 J_3) (Plot.app
    (legal_ieval_const r_4 J_3) (plot_id J_3)))))) a_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_4 J_3) (plot_id J_3))))
