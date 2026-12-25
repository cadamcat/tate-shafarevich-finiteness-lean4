-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Low.Film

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

namespace Film

def showFrames (Z : h.J → h.B.Zone (core a)) (l : Legal Z)
    (lo : ∀ j, h.d.get a j ≤ Z j) (hi : ∀ j, Z j ≤ h.n.get a j) :
    Film h a :=
  ⟨fun j => ⟨Z j,lo j,hi j⟩,by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_mk J) (Plot.app (Plot.app (Hall.legal_room h J) (legal_auto a J)) a_1)) (Plot.app (l J) a_1)) (plot_proof fun i =>
                                 lo (x i))) (plot_proof fun i => hi (x i))⟩

theorem legal_showFrames : Legal (@showFrames r h) := by unfold showFrames; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q5 := (Reel.sig r).toKnobs
                                                                             let q11 := internalSpace Dyn
                                                                             let q12 := h.B.zoneSpace
                                                                             let q17 := trivialSpace Unit
                                                                             have q97 := fun {q76 : q5.Wire} (q77 : NSA.Obj.El h.J → h.B.Zone (core q76)) (q78 : Legal q77) (q79 : ∀ (j : NSA.Obj.El h.J), h.d.get q76 j ≤ q77 j)
                                                                               (q80 : ∀ (j : NSA.Obj.El h.J), q77 j ≤ h.n.get q76 j) (q81 : Probe) => have q95 := (fun (q82 : Probe) (q83 : NSA.Obj.El (Arr q82.obj q81.obj))
                                                                               (q84 : NSA.Obj.El q82.obj → NSA.Obj.El h.J) (q85 : Plot q84) => have q86 := (@legal_auto _ _ _ (@Cable.instAllLegal r) q76 q82 :); have q87 := (Plot.app
                                                                               (Plot.app (@Hall.legal_room r h q82) q86) q85 :); have q88 := (Plot.app (Plot.app (@Sub.legal_mk r.G r.K h.B q82) q87) (Plot.app (q78 q82) q85) :);
                                                                               have q90 := (plot_proof (fun (q89 : NSA.Obj.El q82.obj) => q79 (q84 q89)) :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ q88 (fun (q89 : NSA.Obj.El q82.obj) => q79
                                                                               (q84 q89)) q90 :); have q93 := (plot_proof (fun (q92 : NSA.Obj.El q82.obj) => q80 (q84 q92)) :); (@Plot.app _ _ _ _ _ _ _ _ q91 (fun
                                                                               (q92 : NSA.Obj.El q82.obj) => q80 (q84 q92)) q93 :) :); (@plot_fun q81 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h q76 x)) q11 q12 (fun i =>
                                                                                                                                          instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j =>
                                                                                                                                          { zone := q77 j, lo := q79 j, hi := q80 j }) q95 :)
                                                                             let q102 := Space.hom q17 (Space.hom q17 (Hall.filmSpace h))
                                                                             let q105 := Space.hom q17 q102
                                                                             exact fun (q1 : Probe) => have q107 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → q5.Wire) (q6 : Plot q4) =>
                                                                               have q104 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : (j : NSA.Obj.El q7.obj) → NSA.Obj.El h.J → h.B.Zone (core (q4 (ieval q8 j))))
                                                                               (q10 : Plot q9) => have q101 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q7.obj)) (q15 : ∀ (j : NSA.Obj.El q13.obj), Legal (q9 (ieval q14 j)))
                                                                               (q16 : Plot q15) => have q99 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q13.obj)) (q20 : ∀ (j : NSA.Obj.El q18.obj) (j_1 : NSA.Obj.El h.J), h.d.get (q4
                                                                               (ieval q8 (ieval q14 (ieval q19 j)))) j_1 ≤ q9 (ieval q14 (ieval q19 j)) j_1) (q21 : Plot q20) => have q75 := (fun (q22 : Probe) (q23 : NSA.Obj.El
                                                                               (Arr q22.obj q18.obj)) (q24 : ∀ (j : NSA.Obj.El q22.obj) (j_1 : NSA.Obj.El h.J), q9 (ieval q14 (ieval q19 (ieval q23 j))) j_1 ≤ h.n.get (q4 (ieval q8 (ieval q14
                                                                               (ieval q19 (ieval q23 j))))) j_1) (q25 : Plot q24) => have q26 := (Plot.app (@legal_ieval_const q22.obj q18.obj q23 q22) (plot_id q22) :); have q27 := (Plot.app
                                                                               (@legal_ieval_const q18.obj q13.obj q19 q22) q26 :); have q28 := (Plot.app (@legal_ieval_const q13.obj q7.obj q14 q22) q27 :); have q29 := (Plot.app
                                                                               (@legal_ieval_const q7.obj q2.obj q8 q22) q28 :); have q30 := (Plot.app (@legal_mk r h q22) (Plot.app (Plot.asLegal q6 q22) q29) :); have q49 := (fun
                                                                               (q31 : Probe) (q32 : NSA.Obj.El (Arr q31.obj q22.obj)) (q33 : NSA.Obj.El q31.obj → NSA.Obj.El h.J) (q34 : Plot q33) => have q35 := (Plot.app
                                                                               (@legal_ieval_const q31.obj q22.obj q32 q31) (plot_id q31) :); have q36 := (Plot.app (@legal_ieval_const q22.obj q18.obj q23 q31) q35 :); have q37 := (Plot.app
                                                                               (@legal_ieval_const q18.obj q13.obj q19 q31) q36 :); have q38 := (Plot.app (@legal_ieval_const q13.obj q7.obj q14 q31) q37 :); have q39 := (Plot.app
                                                                               (@legal_ieval_const q7.obj q2.obj q8 q31) q38 :); have q40 := (Plot.app (@Hall.legal_room r h q31) (Plot.app (Plot.asLegal q6 q31) q39) :); have q41 := (Plot.app
                                                                               (@Sub.legal_mk r.G r.K h.B q31) (Plot.app q40 q34) :); have q42 := (Plot.app (Plot.app (Plot.asLegal q10 q31) q38) q34 :); have q44 := (fun
                                                                               (q43 : NSA.Obj.El q31.obj) => q20 (ieval q23 (ieval q32 q43)) (q33 q43) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q41 q42) q44
                                                                               (@plot_proof q31 _ q44) :); have q47 := (fun (q46 : NSA.Obj.El q31.obj) => q24 (ieval q32 q46) (q33 q46) :); (@Plot.app _ _ _ _ _ _ _ _ q45 q47
                                                                               (@plot_proof q31 _ q47) :) :); have q50 := (@plot_fun q22 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4 (ieval q8 (ieval q14 (ieval q19
                                                                               (ieval q23 i))))) x)) q11 q12 (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j =>
                                                                               { zone := q9 (ieval q14 (ieval q19 (ieval q23 i))) j, lo := q20 (ieval q23 i) j, hi := q24 i j }) q49 :);
                                                                               have q73 : (∀ (q51 : NSA.Obj.El q22.obj) (q52 : Probe), Plot (α := fun (i : NSA.Obj.El q52.obj) => (x : NSA.Obj.El h.J) → Obj.Sub (Hall.room h (q4 (ieval q8
                                                                                 (ieval q14 (ieval q19 (ieval q23 q51))))) x)) (S := Space.hom q11 q12) fun (i : NSA.Obj.El q52.obj) (j : NSA.Obj.El h.J) =>
                                                                                 { zone := q9 (ieval q14 (ieval q19 (ieval q23 q51))) j, lo := q20 (ieval q23 q51) j, hi := q24 q51 j }) := (fun (q51 : NSA.Obj.El q22.obj) =>
                                                                               let q57 := (ieval q14 (ieval q19 (ieval q23 q51)) :); have q69 := (q20 (ieval q23 q51) :); have q70 := (q24 q51 :); (fun (q52 : Probe) => have q68 := (fun
                                                                               (q53 : Probe) (q54 : NSA.Obj.El (Arr q53.obj q52.obj)) (q55 : NSA.Obj.El q53.obj → NSA.Obj.El h.J) (q56 : Plot q55) => have q58 := (@legal_auto _ _ _
                                                                               (@Cable.instAllLegal r) (q4 (ieval q8 q57)) q53 :); have q59 := (Plot.app (Plot.app (@Hall.legal_room r h q53) q58) q56 :); have q60 := (Plot.app (q15 (ieval q19
                                                                               (ieval q23 q51)) q53) q56 :); have q61 := (Plot.app (Plot.app (@Sub.legal_mk r.G r.K h.B q53) q59) q60 :); have q63 := (fun (q62 : NSA.Obj.El q53.obj) => q20
                                                                               (ieval q23 q51) (q55 q62) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q61 q63 (@plot_proof q53 _ q63) :); have q66 := (fun (q65 : NSA.Obj.El q53.obj) => q24 q51
                                                                               (q55 q65) :); (@Plot.app _ _ _ _ _ _ _ _ q64 q66 (@plot_proof q53 _ q66) :) :); (@plot_fun q52 (fun i => NSA.Obj.El h.J) (fun i x => Obj.Sub (Hall.room h (q4
                                                                               (ieval q8 q57)) x)) q11 q12 (fun i => instLawElInternalSpaceDyn h.J) (fun i x => Sub.instLawZoneSpace) (fun i j =>
                                                                               { zone := q9 q57 j, lo := q69 j, hi := q70 j }) q68 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q30 q50) q73 (@plot_proof q22 _ q73) :) :); (@plot_fun q18
                                                                               (fun i => ∀ (j : NSA.Obj.El h.J), q9 (ieval q14 (ieval q19 i)) j ≤ h.n.get (q4 (ieval q8 (ieval q14 (ieval q19 i)))) j) (fun i x => Film h (q4 (ieval q8
                                                                               (ieval q14 (ieval q19 i))))) q17 (Hall.filmSpace h) (fun i => instLawTrivialSpaceUnit (∀ (j : NSA.Obj.El h.J), q9 (ieval q14 (ieval q19 i)) j ≤ h.n.get (q4
                                                                               (ieval q8 (ieval q14 (ieval q19 i)))) j)) (fun i x => instLawFilmSpace) (fun i hi =>
                                                                               { still := fun j => { zone := q9 (ieval q14 (ieval q19 i)) j, lo := q20 i j, hi := hi j }, legal_still := q97 (q9 (ieval q14 (ieval q19 i))) (q15 (ieval q19 i))
                                                                                   (q20 i) hi }) q75 :) :); (@plot_fun q13 (fun i => ∀ (j : NSA.Obj.El h.J), h.d.get (q4 (ieval q8 (ieval q14 i))) j ≤ q9 (ieval q14 i) j) (fun i x =>
                                                                               (∀ (j : NSA.Obj.El h.J), q9 (ieval q14 i) j ≤ h.n.get (q4 (ieval q8 (ieval q14 i))) j) → Film h (q4 (ieval q8 (ieval q14 i)))) q17 (Space.hom q17
                                                                               (Hall.filmSpace h)) (fun i => instLawTrivialSpaceUnit (∀ (j : NSA.Obj.El h.J), h.d.get (q4 (ieval q8 (ieval q14 i))) j ≤ q9 (ieval q14 i) j)) (fun i x =>
                                                                               instLawForallHom) (fun i lo hi => { still := fun j => { zone := q9 (ieval q14 i) j, lo := lo j, hi := hi j }, legal_still := q97 (q9 (ieval q14 i))
                                                                                                                     (q15 i) lo hi }) q99 :) :); (@plot_fun q7 (fun i => Legal (q9 i)) (fun i x => (∀ (j : NSA.Obj.El h.J), h.d.get (q4
                                                                               (ieval q8 i)) j ≤ q9 i j) → (∀ (j : NSA.Obj.El h.J), q9 i j ≤ h.n.get (q4 (ieval q8 i)) j) → Film h (q4 (ieval q8 i))) q17 q102 (fun i => instLawTrivialSpaceUnit
                                                                               (Legal (q9 i))) (fun i x => instLawForallHom) (fun i l lo hi =>
                                                                               { still := fun j => { zone := q9 i j, lo := lo j, hi := hi j }, legal_still := q97 (q9 i) l lo hi }) q101 :) :); (@plot_fun q2 (fun i =>
                                                                               NSA.Obj.El h.J → h.B.Zone (core (q4 i))) (fun i x => Legal x → (∀ (j : NSA.Obj.El h.J), h.d.get (q4 i) j ≤ x j) → (∀ (j : NSA.Obj.El h.J), x j ≤ h.n.get
                                                                               (q4 i) j) → Film h (q4 i)) (Space.hom q11 q12) q105 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i Z l lo hi =>
                                                                               { still := fun j => { zone := Z j, lo := lo j, hi := hi j }, legal_still := q97 Z l lo hi }) q104 :) :);
                                                                               (@plot_fun q1 (fun i => q5.Wire) (fun i x => (Z : NSA.Obj.El h.J → h.B.Zone
                                                                                  (core x)) → Legal Z → (∀ (j : NSA.Obj.El h.J), h.d.get x j ≤ Z j) → (∀ (j : NSA.Obj.El h.J), Z j ≤ h.n.get x j) → Film h x) (internalSpace Dyn) (Space.hom
                                                                                  (Space.hom q11 q12) q105) (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {a} Z l lo hi =>
                                                                                  { still := fun j => { zone := Z j, lo := lo j, hi := hi j }, legal_still := q97 Z l lo hi }) q107 :))

variable {I : NSA.Obj.{0}} [r.L.Small I] {A : I → r.sig.Wire}

open Classical in
def pi (U : ∀ i, Film h (A i)) : Film h (Knobs.pi A) :=
  if k : Legal A ∧ Legal U then
    showFrames (fun j => Zone.pi (fun i => (U i).frame j))
      (by rcases k with ⟨_,_⟩; exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_pi J) (legal_auto I J)) (plot_proof fun i => reelSmall)) (plot_fun fun J_1 r_2 x a => Plot.app (legal_w J_1)
                          (Plot.app (‹Legal A› J_1) a))) (plot_fun fun J_1 r_2 x_1 a_1 => Plot.app (Plot.app (Plot.app (legal_frame J_1) (Plot.app (‹Legal A› J_1) a_1)) (Plot.app (‹Legal U› J_1) a_1)) (Plot.app (Plot.asLegal a J_1)
        (Plot.app (legal_ieval_const r_2 J_1) (plot_id J_1)))))
      (by
        rcases k with ⟨hA,hU⟩
        intro j; rw [h.d.pi j hA]
        exact Zone.pi_mono (hW := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) a))
          (hV := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_frame J) (Plot.app (hA J) a)) (Plot.app (hU J) a)) (legal_auto j J)) fun i => (U i).lo j)
      (by
        rcases k with ⟨hA,hU⟩
        intro j; rw [h.n.pi j hA]
        exact Zone.pi_mono (hW := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_w J) (Plot.app (hA J) a))
          (hV := by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (h.n.legal_get J) (Plot.app (hA J) a)) (legal_auto j J)) fun i => (U i).hi j)
  else ⊥

theorem legal_pi : Legal (@pi r h) := by
  suffices p4h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), Scale.Small r.L (x i)), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El
    (x i) → (Reel.sig r).Wire), Plot x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (i_1 : NSA.Obj.El (x i)) → Film h (x_2 i i_1)), Plot x_3 → Plot fun i => pi (x_3 i) from fun I => plot_fun fun J r_1 x a => plot_fun fun J_1 r_2 x_1 a_1 => plot_fun
    fun J_2 r_3 x_2 a_2 => plot_fun fun J_3 r_4 x_3 a_3 => p4h J_3 (fun j => x (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a r_2) r_3) r_4) (fun j => x_1 (ieval r_3 (ieval r_4 j))) (Plot.reindex
    (Plot.reindex a_1 r_3) r_4) (fun j => x_2 (ieval r_4 j)) (Plot.reindex a_2 r_4) x_3 a_3
  refine fun P I hI hsm _hsm A hA U hU => (?_ : Plot fun i => pi (U i))
  simp only [pi,dif_pos <| And.intro (hA.legal _) (hU.legal _)]
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := @Knobs.Coherent.legal_pi _ (@instCoherentKnobs r) P
   have q3 := fun (q2 : NSA.Obj.El P.obj) => @arLow _ _ (hsm q2)
   have q4 := @Plot.app _ _ _ _ _ _ _ _ (Plot.app q1 hI) q3 (plot_proof q3)
   have q5 := Plot.app (@legal_showFrames r h P) (Plot.app q4 hA)
   let q10 := internalSpace Dyn
   let q24 := r.K.toKnobs
   let q37 := h.B.zoneSpace
   have q39 := fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj P.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El h.J) (q9 : Plot q8) => have q11 := (Plot.app (@legal_ieval_const q6.obj P.obj q7 q6) (plot_id q6) :); have q12 := (Plot.app
     (@Zone.legal_pi r.G r.K h.B q6) (Plot.app (Plot.asLegal hI q6) q11) :); have q14 := (fun (q13 : NSA.Obj.El q6.obj) => @reelSmall _ _ (hsm (ieval q7 q13)) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 q14 (plot_proof q14) :);
     have q23 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q6.obj)) (q18 : (j : NSA.Obj.El q16.obj) → NSA.Obj.El (I (ieval q7 (ieval q17 j)))) (q19 : Plot q18) => have q20 := (Plot.app (@legal_ieval_const q16.obj q6.obj q17 q16)
     (plot_id q16) :); have q21 := (Plot.app (@legal_ieval_const q6.obj P.obj q7 q16) q20 :); have q22 := (Plot.app (Plot.app (Plot.asLegal hA q16) q21) q19 :); (Plot.app (@legal_w r q16) q22 :) :); have q25 := (@plot_fun q6 (fun i =>
     NSA.Obj.El (I (ieval q7 i))) (fun i x => q24.Wire) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (I (ieval q7 i))) (fun i x => q24.wireLaw) (fun i i_1 => (A (ieval q7 i) i_1).w) q23 :); have q36 := (fun (q26 : Probe)
     (q27 : NSA.Obj.El (Arr q26.obj q6.obj)) (q28 : (j : NSA.Obj.El q26.obj) → NSA.Obj.El (I (ieval q7 (ieval q27 j)))) (q29 : Plot q28) => have q30 := (Plot.app (@legal_ieval_const q26.obj q6.obj q27 q26) (plot_id q26) :);
     have q31 := (Plot.app (@legal_ieval_const q6.obj P.obj q7 q26) q30 :); have q32 := (Plot.app (Plot.app (Plot.asLegal hA q26) q31) q29 :); have q33 := (Plot.app (Plot.app (Plot.asLegal hU q26) q31) q29 :); have q34 := (Plot.app
     (Plot.app (@legal_frame r h q26) q32) q33 :); (Plot.app q34 (Plot.app (Plot.asLegal q9 q26) q30) :) :); have q38 := (@plot_fun q6 (fun i => NSA.Obj.El (I (ieval q7 i))) (fun i x => h.B.Zone (core (A (ieval q7 i) x))) q10 q37 (fun i =>
     instLawElInternalSpaceDyn (I (ieval q7 i))) (fun i x => h.B.zoneLaw (core (A (ieval q7 i) x))) (fun i i_1 => frame (U (ieval q7 i) i_1) (q8 i)) q36 :); (Plot.app (Plot.app q15 q25) q38 :)
   have q40 := @reelSmall r
   have q41 := @plot_fun P (fun i => NSA.Obj.El h.J) (fun i x => h.B.Zone (Knobs.pi fun i_1 => (A i i_1).w)) q10 q37 (fun i => instLawElInternalSpaceDyn h.J) (fun i x => h.B.zoneLaw (Knobs.pi fun i_1 => (A i i_1).w)) (fun i j => Zone.pi
     fun i_1 => frame (U i i_1) j) q39
   have q76 := fun (q42 : NSA.Obj.El P.obj) => have q43 := (And.intro (@Plot.legal P _ _ _ A hA q42) (Plot.legal hU q42) :); have q72 := (@reelSmall _ _ (hsm q42) :); have q74 := (fun (q44 : Legal (A q42)) (q45 : Legal (U q42))
     (q46 : Probe) => have q71 := (fun (q47 : Probe) (q48 : NSA.Obj.El (Arr q47.obj q46.obj)) (q49 : NSA.Obj.El q47.obj → NSA.Obj.El h.J) (q50 : Plot q49) => have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
     (I q42) q47 :); have q53 := (fun (q52 : NSA.Obj.El q47.obj) => @reelSmall _ _ (hsm q42) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Zone.legal_pi r.G r.K h.B q47) q51) q53 (plot_proof q53) :); have q60 := (fun (q55 : Probe)
     (q56 : NSA.Obj.El (Arr q55.obj q47.obj)) (q57 : NSA.Obj.El q55.obj → NSA.Obj.El (I q42)) (q58 : Plot q57) => Plot.app (@legal_w r q55) (Plot.app (q44 q55) q58) :); have q61 := (@plot_fun q47 (fun i => NSA.Obj.El (I q42)) (fun i x =>
     q24.Wire) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (I q42)) (fun i x => q24.wireLaw) (fun i i_1 => (A q42 i_1).w) q60 :); have q69 := (fun (q62 : Probe) (q63 : NSA.Obj.El (Arr q62.obj q47.obj))
     (q64 : NSA.Obj.El q62.obj → NSA.Obj.El (I q42)) (q65 : Plot q64) => have q66 := (Plot.app (@legal_frame r h q62) (Plot.app (q44 q62) q65) :); have q67 := (Plot.app (@legal_ieval_const q62.obj q47.obj q63 q62) (plot_id q62) :);
     (Plot.app (Plot.app q66 (Plot.app (q45 q62) q65)) (Plot.app (Plot.asLegal q50 q62) q67) :) :); have q70 := (@plot_fun q47 (fun i => NSA.Obj.El (I q42)) (fun i x => h.B.Zone (core (A q42 x))) q10 q37 (fun i => instLawElInternalSpaceDyn
     (I q42)) (fun i x => h.B.zoneLaw (core (A q42 x))) (fun i i_1 => frame (U q42 i_1) (q49 i)) q69 :); (Plot.app (Plot.app q54 q61) q70 :) :); (@plot_fun q46 (fun i => NSA.Obj.El h.J) (fun i x => h.B.Zone (Knobs.pi fun i =>
     (A q42 i).w)) q10 q37 (fun i => instLawElInternalSpaceDyn h.J) (fun i x => h.B.zoneLaw (Knobs.pi fun i => (A q42 i).w)) (fun i j => Zone.pi fun i => frame (U q42 i) j) q71 :) :);
     (@And.casesOn _ _ (fun x => Legal fun j => Zone.pi fun i => frame (U q42 i) j) q43 q74 :)
   have q77 := @Plot.app _ _ _ _ _ _ _ _ (Plot.app q5 q41) q76 (@plot_proof P _ q76)
   have q110 := fun (q78 : NSA.Obj.El P.obj) => have q79 := (And.intro (@Plot.legal P _ _ _ A hA q78) (Plot.legal hU q78) :); have q83 := (@reelSmall _ _ (hsm q78) :); have q108 := (fun (q80 : Legal (A q78)) (q81 : Legal (U q78))
     (q82 : NSA.Obj.El h.J) => have q84 := (@congrArg _ Prop _ _ (fun _a => _a ≤ Zone.pi fun i => frame (U q78 i) q82) (@Wall.pi _ h.B h.J h.d _ (hsm q78) _ q82 q80) :); have q86 := (fun (q85 : NSA.Obj.El (I q78)) => @lo r h (A q78 q85)
     (U q78 q85) q82 :); have q95 := (fun (q87 : Probe) => have q93 := (fun (q88 : Probe) (q89 : NSA.Obj.El (Arr q88.obj q87.obj)) (q90 : NSA.Obj.El q88.obj → NSA.Obj.El (I q78)) (q91 : Plot q90) => Plot.app (@legal_core r q88) (Plot.app
     (q80 q88) q91) :); (@plot_fun q87 (fun i => NSA.Obj.El (I q78)) (fun i x => q24.Wire) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (I q78)) (fun i x => q24.wireLaw) (fun i i_1 => core (A q78 i_1)) q93 :) :);
     have q106 := (fun (q96 : Probe) => have q104 := (fun (q97 : Probe) (q98 : NSA.Obj.El (Arr q97.obj q96.obj)) (q99 : NSA.Obj.El q97.obj → NSA.Obj.El (I q78)) (q100 : Plot q99) => have q101 := (Plot.app (@legal_frame r h q97) (Plot.app
     (q80 q97) q100) :); have q102 := (@legal_auto _ _ _ (NSA.instAllLegalEl h.J) q82 q97 :); (Plot.app (Plot.app q101 (Plot.app (q81 q97) q100)) q102 :) :); (@plot_fun q96 (fun i => NSA.Obj.El (I q78)) (fun i x => h.B.Zone (core
     (A q78 x))) q10 q37 (fun i => instLawElInternalSpaceDyn (I q78)) (fun i x => h.B.zoneLaw (core (A q78 x))) (fun i i_1 => frame (U q78 i_1) q82) q104 :) :); (Eq.mpr (_root_.id q84) (@Zone.pi_mono _ _ _ _ q83 _ _ _ q86 q95 q106) :) :);
     (@And.casesOn _ _ (fun x => ∀ (j : NSA.Obj.El h.J), h.d.get (Knobs.pi (A q78)) j ≤ Zone.pi fun i => frame (U q78 i) j) q79 q108 :)
   have q111 := @Plot.app _ _ _ _ _ _ _ _ q77 q110 (@plot_proof P _ q110)
   have q143 := fun (q112 : NSA.Obj.El P.obj) => have q113 := (And.intro (@Plot.legal P _ _ _ A hA q112) (Plot.legal hU q112) :); have q117 := (@reelSmall _ _ (hsm q112) :); have q141 := (fun (q114 : Legal (A q112)) (q115 : Legal (U q112))
     (q116 : NSA.Obj.El h.J) => have q118 := (@congrArg _ Prop _ _ (fun _a => (Zone.pi fun i => frame (U q112 i) q116) ≤ _a) (@Wall.pi _ h.B h.J h.n _ (hsm q112) _ q116 q114) :); have q120 := (fun (q119 : NSA.Obj.El (I q112)) => @hi r h
     (A q112 q119) (U q112 q119) q116 :); have q129 := (fun (q121 : Probe) => have q127 := (fun (q122 : Probe) (q123 : NSA.Obj.El (Arr q122.obj q121.obj)) (q124 : NSA.Obj.El q122.obj → NSA.Obj.El (I q112)) (q125 : Plot q124) => Plot.app
     (@legal_w r q122) (Plot.app (q114 q122) q125) :); (@plot_fun q121 (fun i => NSA.Obj.El (I q112)) (fun i x => q24.Wire) q10 (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (I q112)) (fun i x => q24.wireLaw) (fun i i_1 =>
     (A q112 i_1).w) q127 :) :); have q139 := (fun (q130 : Probe) => have q137 := (fun (q131 : Probe) (q132 : NSA.Obj.El (Arr q131.obj q130.obj)) (q133 : NSA.Obj.El q131.obj → NSA.Obj.El (I q112)) (q134 : Plot q133) =>
     have q135 := (Plot.app (@Wall.legal_get r h.B h.J h.n q131) (Plot.app (q114 q131) q134) :); have q136 := (@legal_auto _ _ _ (NSA.instAllLegalEl h.J) q116 q131 :); (Plot.app q135 q136 :) :); (@plot_fun q130 (fun i => NSA.Obj.El
     (I q112)) (fun i x => h.B.Zone (core (A q112 x))) q10 q37 (fun i => instLawElInternalSpaceDyn (I q112)) (fun i x => h.B.zoneLaw (core (A q112 x))) (fun i i_1 => h.n.get (A q112 i_1) q116) q137 :) :); (Eq.mpr (_root_.id q118)
     (@Zone.pi_mono _ _ _ _ q117 _ _ _ q120 q129 q139) :) :); (@And.casesOn _ _ (fun x => ∀ (j : NSA.Obj.El h.J), (Zone.pi fun i => frame (U q112 i) j) ≤ h.n.get (Knobs.pi (A q112)) j) q113 q141 :)
   exact @Plot.app _ _ _ _ _ _ _ _ q111 q143 (@plot_proof P _ q143))

variable {U : ∀ i, Film h (A i)}

theorem frame_pi (hA : Legal A) (hU : Legal U) (j) :
    (pi U).frame j = Zone.pi (fun i => (U i).frame j) := by
  rw [pi,dif_pos ⟨hA,hU⟩]
  rfl

theorem pi_bot (hA : Legal A) :
    pi (fun i => (⊥ : Film h (A i))) = ⊥ := by
  apply byFrame
  intro j
  rw [frame_pi hA (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_bot J) (Plot.app (hA J) a)), frame_bot]
  exact (h.d.pi j hA).symm

theorem still_pi_mem (hA : Legal A) (hU : Legal U) (j) (x : (h.room (Knobs.pi A) j).El ⊤) :
    x ∈ₕ (pi U).still j ↔ ∀ i, h.step (Knobs.eval A i) j x ∈ₕ (U i).still j := by
  induction x using El.ind with | view p hp =>
  simp only [Hall.step_view, Sub.view_mem, up_eval hA]
  change p ∈ₕ (pi U).frame j ↔
    ∀ i, h.B.act (Knobs.eval (fun k => core (A k)) i) p ∈ₕ (U i).frame j
  rw [frame_pi hA hU]
  exact Zone.mem_pi (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (legal_core J) (Plot.app (hA J) a))
    (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (legal_frame J) (Plot.app (hA J) a)) (Plot.app (hU J) a)) (legal_auto j J))

theorem montage_pi (hA : Legal A) (hU : Legal U) :
    (pi U).montage =
      ⋀ₕ i, (h.shift (Knobs.eval A i)).preimage (U i).montage := by
  ext x
  (suffices q0 : (∀ (j : NSA.Obj.El h.J) (i : NSA.Obj.El I), Sub.contains ((U i).still j) (Hom.apply (Hall.step h (Knobs.eval A i) j) (El.eval x j))) ↔ ∀ (i : NSA.Obj.El I) (j : NSA.Obj.El h.J), Sub.contains ((U i).still j) (Hom.apply
     (Hall.step h (Knobs.eval A i) j) (El.eval x j)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q1 := @mem_montage _ _ (Knobs.pi A) _ (@topSmall _ _ (@Hall.small r h)) (pi U) x
      have q3 := @Hall.small r h
      have q5 := fun (q2 : NSA.Obj.El h.J) => have q4 := (@still_pi_mem _ _ _ qi1 _ _ hA hU q2 (El.eval x q2) :); (propext q4 :)
      have q6 := @congrArg _ (Prop → Prop) _ _ Iff (Eq.trans (propext q1) (forall_congr q5))
      let q26 := fun i => Hom.preimage (Hall.shift h (Knobs.eval A i)) (montage (U i))
      have q28 := fun (q7 : Probe) => have q25 := (fun (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q7.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El I) (q11 : Plot q10) => have q12 := (@legal_auto _ _ _ (@Obj.instAllLegal r.G r.K h.B)
        (Hall.box h (Knobs.pi A)) q8 :); have q13 := (Plot.app (@Hom.legal_preimage r.G r.K h.B q8) q12 :); have q14 := (Plot.app (@Hall.legal_box r h q8) (Plot.app (hA q8) q11) :); have q15 := (@legal_auto _ _ _ (@Cable.instAllLegal r)
        (Knobs.pi A) q8 :); have q16 := (Plot.app (Plot.app (@Hall.legal_shift r h q8) q15) (Plot.app (hA q8) q11) :); have q17 := (@Knobs.Coherent.legal_eval _ (@instCoherentKnobs r) q8 :); have q18 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (GermKit.U.standard Type)) I q8 :); have q20 := (plot_proof (fun (q19 : NSA.Obj.El q8.obj) => @arLow _ _ qi1) :); have q21 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q17 q18) (fun (q19 : NSA.Obj.El q8.obj) =>
        @arLow _ _ qi1) q20 :); have q22 := (Plot.app q16 (Plot.app (Plot.app q21 (hA q8)) q11) :); have q23 := (Plot.app (@legal_montage r h q8) (Plot.app (hA q8) q11) :); (Plot.app (Plot.app (Plot.app q13 q14) q22) (Plot.app q23 (Plot.app
        (hU q8) q11)) :) :); (@plot_fun q7 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (Hall.box h (Knobs.pi A))) (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => Sub.instLawZoneSpace) (fun i =>
                                q26) q25 :)
      have q29 := @_root_.id ((Legal q26)) q28
      have q30 := @Sub.mem_meet _ _ _ _ _ (@reelSmall _ _ qi1) _ _ (@topSmall _ _ (@reelSmall _ _ qi1)) x q29
      have q39 := fun (q31 : NSA.Obj.El I) => have q32 := (@Hom.mem_preimage r.G r.K h.B ⊤ (Hall.box h (Knobs.pi A)) (Hall.box h (A q31)) (Hall.shift h (Knobs.eval A q31)) (montage (U q31)) x :); have q33 := (@mem_montage _ _ (A q31) _
        (@topSmall _ _ (@Hall.small r h)) (U q31) (Hom.apply (Hall.shift h (Knobs.eval A q31)) x) :); have q37 := (fun (q34 : NSA.Obj.El h.J) => have q35 := (@Hall.eval_shift r h (Knobs.pi A) (A q31) (Knobs.eval A q31) ⊤ x q34 :);
        (@congrArg _ Prop _ _ (Sub.contains ((U q31).still q34)) q35 :) :); (Eq.trans (propext q32) (Eq.trans (propext q33) (forall_congr q37)) :)
      have q40 := congr q6 (Eq.trans (propext q30) (forall_congr q39))
      exact Eq.mpr (_root_.id q40) q0))
  exact forall_comm

end Film

namespace Hall

variable (h : Hall r) {s : Obs r.G} {I : NSA.Obj.{0}}
  [r.L.Small I] [s.q.Small I] {A : I → r.sig.Wire}

theorem mem_pi {U : ∀ i, Film h (A i)} (hA : Legal A) (hU : Legal U)
    (x : (h.box (Knobs.pi A)).El s) :
    x ∈ₕ (Film.pi U).montage ↔ ∀ i, h.shift (Knobs.eval A i) x ∈ₕ (U i).montage := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q20 := fun i => Hom.preimage (shift h (Knobs.eval A i)) (Film.montage (U i))
   have q22 := fun (q1 : Probe) => have q19 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (@Obj.instAllLegal r.G r.K h.B) (box h
     (Knobs.pi A)) q2 :); have q7 := (Plot.app (@legal_box r h q2) (Plot.app (hA q2) q5) :); have q8 := (Plot.app (Plot.app (@Hom.legal_preimage r.G r.K h.B q2) q6) q7 :); have q9 := (@legal_auto _ _ _ (@Cable.instAllLegal r)
     (Knobs.pi A) q2 :); have q10 := (Plot.app (Plot.app (@legal_shift r h q2) q9) (Plot.app (hA q2) q5) :); have q11 := (@Knobs.Coherent.legal_eval _ (@instCoherentKnobs r) q2 :); have q12 := (@legal_auto _ _ _ (NSA.instAllLegalEl
     (GermKit.U.standard Type)) I q2 :); have q14 := (plot_proof (fun (q13 : NSA.Obj.El q2.obj) => @arLow _ _ qi1) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q11 q12) (fun (q13 : NSA.Obj.El q2.obj) => @arLow _ _ qi1) q14 :);
     have q16 := (Plot.app q10 (Plot.app (Plot.app q15 (hA q2)) q5) :); have q17 := (Plot.app (@Film.legal_montage r h q2) (Plot.app (hA q2) q5) :); (Plot.app (Plot.app q8 q16) (Plot.app q17 (Plot.app (hU q2) q5)) :) :);
     (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj.Sub (box h (Knobs.pi A))) (internalSpace Dyn) h.B.zoneSpace (fun i => instLawElInternalSpaceDyn I) (fun i x => Sub.instLawZoneSpace) (fun i => q20) q19 :)
   have q23 := @_root_.id ((Legal q20)) q22
   have q24 := @Sub.mem_meet _ _ _ _ _ (@reelSmall _ _ qi1) _ _ qi2 x q23
   have q25 := Eq.trans (@congrFun' _ Prop _ _ (@congrArg _ _ _ _ _ (@Film.montage_pi r h I qi1 A U hA hU)) x) (propext q24)
   have q28 := fun (q26 : NSA.Obj.El I) => have q27 := (@Hom.mem_preimage r.G r.K h.B s (box h (Knobs.pi A)) (box h (A q26)) (shift h (Knobs.eval A q26)) (Film.montage (U q26)) x :); (propext q27 :)
   have q29 := @congrArg _ (Prop → Prop) _ _ Iff (Eq.trans q25 (forall_congr q28))
   have q30 := congrFun' q29 (∀ (i : NSA.Obj.El I), Sub.contains (Film.montage (U i)) (Hom.apply (shift h (Knobs.eval A i)) x))
   exact of_eq_true (Eq.trans q30 (@iff_self _)))

theorem joint (hA : Legal A) (x y : (h.box (Knobs.pi A)).El s)
    (e : ∀ i, h.shift (Knobs.eval A i) x = h.shift (Knobs.eval A i) y) :
    x = y := by
  have : x - y ∈ₕ (Film.pi (fun i => (⊥ : Film h (A i)))).montage :=
    (h.mem_pi hA (by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Film.legal_bot J) (Plot.app (hA J) a)) _).mpr fun i => by simp [e]
  simpa [Film.pi_bot hA, sub_eq_zero] using this

def tuple (x : ∀ i, (h.box (A i)).El s) : (h.box (Knobs.pi A)).El s :=
  ∑ₑ i, h.shift (Knobs.single A i) (x i)

theorem legal_tuple :
    Legal (fun I [r.L.Small I] [s.q.Small I] =>
      @tuple r h s I inferInstance) := by unfold tuple; (set_option backward.isDefEq.respectTransparency false in
                                                         let q17 := (Reel.sig r).toKnobs
                                                         let q23 := Space.witness (h.B.pinSpace s)
                                                         let q24 := Space.hom (internalSpace Dyn) q23
                                                         let q72 := Space.hom q24 q23
                                                         let q75 := Space.hom (Space.hom (internalSpace Dyn) (internalSpace Dyn)) q72
                                                         let q78 := Space.hom (trivialSpace Unit) q75
                                                         exact fun (q1 : Probe) => have q80 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) => have q77 := (fun
                                                           (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : NSA.Obj.El q6.obj), Scale.Small r.L (q4 (ieval q7 j))) (q9 : Plot q8) => have q74 := (fun (q10 : Probe)
                                                           (q11 : NSA.Obj.El (Arr q10.obj q6.obj)) (q12 : ∀ (j : NSA.Obj.El q10.obj), Scale.Small s.q (q4 (ieval q7 (ieval q11 j)))) (q13 : Plot q12) => have q71 := (fun (q14 : Probe)
                                                           (q15 : NSA.Obj.El (Arr q14.obj q10.obj)) (q16 : (j : NSA.Obj.El q14.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 j)))) → q17.Wire) (q18 : Plot q16) => have q69 := (fun
                                                           (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q14.obj)) (q21 : (j : NSA.Obj.El q19.obj) → (i : NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 j)))))) → HX.Obj.El (box h
                                                           (q16 (ieval q20 j) i)) s) (q22 : Plot q21) => have q25 := (@Knobs.Coherent.legal_pi _ (@instCoherentKnobs r) q19 :); have q26 := (Plot.app
                                                           (@legal_ieval_const q19.obj q14.obj q20 q19) (plot_id q19) :); have q27 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q19) q26 :); have q28 := (Plot.app
                                                           (@legal_ieval_const q10.obj q6.obj q11 q19) q27 :); have q29 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q19) q28 :); have q30 := (Plot.app q25 (Plot.app
                                                           (Plot.asLegal q5 q19) q29) :); have q33 := (fun (q31 : NSA.Obj.El q19.obj) => @arLow _ _ (q8 (ieval q11 (ieval q15 (ieval q20 q31)))) :);
                                                           have q34 := (@Plot.app _ _ _ _ _ _ _ _ q30 q33 (@plot_proof q19 _ q33) :); have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q18 q19) q26) :); have q36 := (Plot.app
                                                           (@El.legal_sum r.G r.K h.B s q19) (Plot.app (@legal_box r h q19) q35) :); have q37 := (Plot.app q36 (Plot.app (Plot.asLegal q5 q19) q29) :); have q40 := (fun
                                                           (q38 : NSA.Obj.El q19.obj) => @inferInstance _ (q12 (ieval q15 (ieval q20 q38))) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ q37 q40 (@plot_proof q19 _ q40) :); have q67 := (fun
                                                           (q42 : Probe) (q43 : NSA.Obj.El (Arr q42.obj q19.obj)) (q44 : (j : NSA.Obj.El q42.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 (ieval q43 j)))))))
                                                           (q45 : Plot q44) => have q46 := (Plot.app (@legal_ieval_const q42.obj q19.obj q43 q42) (plot_id q42) :); have q47 := (Plot.app (@legal_ieval_const q19.obj q14.obj q20 q42) q46 :);
                                                           have q48 := (Plot.app (Plot.app (Plot.asLegal q18 q42) q47) q45 :); have q49 := (Plot.app (@Hom.legal_apply r.G r.K h.B s q42) (Plot.app (@legal_box r h q42) q48) :);
                                                           have q50 := (@Knobs.Coherent.legal_pi _ (@instCoherentKnobs r) q42 :); have q51 := (Plot.app (@legal_ieval_const q14.obj q10.obj q15 q42) q47 :); have q52 := (Plot.app
                                                           (@legal_ieval_const q10.obj q6.obj q11 q42) q51 :); have q53 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q42) q52 :); have q54 := (Plot.app q50 (Plot.app
                                                           (Plot.asLegal q5 q42) q53) :); have q57 := (fun (q55 : NSA.Obj.El q42.obj) => have q56 := (q8 (ieval q11 (ieval q15 (ieval q20 (ieval q43 q55)))) :); (@arLow _ _ q56 :) :);
                                                           have q58 := (@Plot.app _ _ _ _ _ _ _ _ q54 q57 (@plot_proof q42 _ q57) :); have q59 := (Plot.app q58 (Plot.app (Plot.asLegal q18 q42) q47) :); have q60 := (Plot.app (Plot.app
                                                           (@legal_shift r h q42) q48) q59 :); have q61 := (@Knobs.Coherent.legal_single _ (@instCoherentKnobs r) q42 :); have q62 := (Plot.app q61 (Plot.app (Plot.asLegal q5 q42) q53) :);
                                                           have q63 := (@Plot.app _ _ _ _ _ _ _ _ q62 q57 (@plot_proof q42 _ q57) :); have q64 := (Plot.app q63 (Plot.app (Plot.asLegal q18 q42) q47) :); have q65 := (Plot.app (Plot.app q49
                                                           (Plot.app (@legal_box r h q42) q59)) (Plot.app q60 (Plot.app q64 q45)) :); have q66 := (Plot.app (Plot.app (Plot.asLegal q22 q42) q46) q45 :); (Plot.app q65 q66 :) :);
                                                           have q68 := (@plot_fun q19 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 i)))))) (fun i x => HX.Obj.El (box h (Knobs.pi (q16 (ieval q20 i)))) s)
                                                           (internalSpace Dyn) q23 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q11 (ieval q15 (ieval q20 i)))))) (fun i x => instLawElWitnessPinSpace) (fun i i_1 => Hom.apply
                                                           (shift h (Knobs.single (q16 (ieval q20 i)) i_1)) (q21 i i_1)) q67 :); (Plot.app q41 q68 :) :); (@plot_fun q14 (fun i => (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q11
                                                           (ieval q15 i))))) → HX.Obj.El (box h (q16 i i_1)) s) (fun i x => HX.Obj.El (box h (Knobs.pi (q16 i))) s) q24 q23 (fun i => instLawForallHom) (fun i x => instLawElWitnessPinSpace)
                                                           (fun i x => El.sum fun i_1 => Hom.apply (shift h (Knobs.single (q16 i) i_1)) (x i_1)) q69 :) :); (@plot_fun q10 (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q11 i))) → q17.Wire)
                                                           (fun i x => ((i : NSA.Obj.El (q4 (ieval q7 (ieval q11 i)))) → HX.Obj.El (box h (x i)) s) → HX.Obj.El (box h (Knobs.pi x)) s) (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0})
                                                           (internalSpace.{2} Dyn.{1})) q72 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i {A} x => El.sum fun i_1 => Hom.apply (shift h (Knobs.single A i_1))
                                                           (x i_1)) q71 :) :); (@plot_fun q6 (fun i => Scale.Small s.q (q4 (ieval q7 i))) (fun i x => {A : NSA.Obj.El (q4 (ieval q7 i)) → q17.Wire} → ((i : NSA.Obj.El (q4
                                                           (ieval q7 i))) → HX.Obj.El (box h (A i)) s) → HX.Obj.El (box h (Knobs.pi A)) s) (trivialSpace Unit) q75 (fun i => instLawTrivialSpaceUnit (Scale.Small s.q (q4 (ieval q7 i))))
                                                           (fun i x => instLawForallHom) (fun i [Scale.Small s.q (q4 (ieval q7 i))] {A} x => El.sum fun i_1 => Hom.apply (shift h (Knobs.single A i_1)) (x i_1)) q74 :) :); (@plot_fun q2
                                                           (fun i => Scale.Small r.L (q4 i)) (fun i x => [Scale.Small s.q (q4 i)] → {A : NSA.Obj.El (q4 i) → q17.Wire} → ((i : NSA.Obj.El (q4 i)) → HX.Obj.El (box h (A i)) s) → HX.Obj.El
                                                           (box h (Knobs.pi A)) s) (trivialSpace Unit) q78 (fun i => instLawTrivialSpaceUnit (Scale.Small r.L (q4 i))) (fun i x => instLawForallHom) (fun i [Scale.Small r.L
                                                           (q4 i)] [Scale.Small s.q (q4 i)] {A} x => El.sum fun i_1 => Hom.apply (shift h (Knobs.single A i_1)) (x i_1)) q77 :) :);
                                                           (@plot_fun q1 (fun i => Obj) (fun i x => [Scale.Small r.L x] → [Scale.Small s.q x] → {A : NSA.Obj.El x → q17.Wire} → ((i : NSA.Obj.El x) → HX.Obj.El (box h (A i)) s) → HX.Obj.El
                                                              (box h (Knobs.pi A)) s) (internalSpace Dyn) (Space.hom (trivialSpace Unit) q78) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom)
                                                              (fun i I [Scale.Small r.L I] [Scale.Small s.q I] {A} x => El.sum fun i => Hom.apply (shift h (Knobs.single A i)) (x i)) q80 :))

theorem tuple_get (hA : Legal A) {x : ∀ i, (h.box (A i)).El s} (hx : Legal x) (i : I) :
    h.shift (Knobs.eval A i) (h.tuple x) = x i := by
  rw [tuple, Hom.apply_sum (hx := by exact fun I_1 => plot_fun fun J r_1 x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_apply J) (Plot.app (legal_box h J) (Plot.app (hA J) a))) (legal_auto (box h (Knobs.pi A)) J)) (Plot.app
                                       (Plot.app (Plot.app (legal_shift h J) (Plot.app (hA J) a)) (legal_auto (Knobs.pi A) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Knobs.Coherent.legal_single J) (legal_auto I J)) (plot_proof fun i =>
                                       arLow)) (hA J)) a))) (Plot.app (hx J) a)) (h.shift (Knobs.eval A i)), El.sum_eq_single i]
  · rw [← Hom.comp_apply, ← shift_comp, Knobs.Coherent.eval_single_self hA]
    simp
  · intro j ne
    rw [← Hom.comp_apply, ← shift_comp,
      Knobs.Coherent.eval_single_of_ne (Ne.symm ne) hA]
    simp

end Hall
