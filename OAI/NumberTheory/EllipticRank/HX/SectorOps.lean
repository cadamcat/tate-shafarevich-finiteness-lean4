-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Sector
public import OAI.NumberTheory.EllipticRank.HX.Tail
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

namespace Obj.Sector

variable {X Y : C.Obj} [G.Small I] {A : I → C.Obj}

/-- Componentwise image. -/
def image (f : X ⟶ₕ Y) (a : X.Sector) : Y.Sector :=
  ⟨_,_,f.image_mono a.le⟩

def preimage (f : X ⟶ₕ Y) (b : Y.Sector) : X.Sector :=
  ⟨_,_,f.preimage_mono b.le⟩

def pi (u : ∀ i, (A i).Sector) (hA : Legal A) (hu : Legal u) :
    (Πₕ i, A i).Sector :=
  ⟨_,_,Sub.pi_mono (hA := by exact fun I => hA I) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_hi J) (Plot.app (hA J) a)) (Plot.app (hu J) a)) (fun i => (u i).le)⟩

def pow (a : X.Sector) (I : NSA.Obj.{0}) [G.Small I] : (X.pow I).Sector :=
  pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hu := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (fun _ => a)

def fragment (a : (Πₕ i, A i).Sector) (i : I) : (A i).Sector :=
  ⟨_,_,Sub.fragment_mono a.le i⟩

theorem legal_image : Legal (@image G kx C) := by unfold image; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                    (Arr ↑J_1 ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Hom (x (ieval r
                                                    (ieval r_1 j))) (x_1 (ieval r_1 j))) (a_2 : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → Sector (x (ieval r (ieval r_1
                                                    (ieval r_2 j))))) (a_3 : Plot x_3) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                    (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                    (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                    (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (legal_lo J_3) (Plot.app
                                                    (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) a_3))) (Plot.app (Plot.app (Plot.app
                                                    (Plot.app (Hom.legal_image J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                    (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app
                                                    (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (legal_hi J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                                    (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) a_3))) (plot_proof fun (i : NSA.Obj.El ↑J_3) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} (f : Hom X Y)
  (a : Sector X) => Hom.image_mono f a.le) (x_2 (ieval r_2 i)) (x_3 i))
theorem legal_preimage : Legal (@preimage G kx C) := by unfold preimage; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → HX.Obj C) (a : Plot x) => plot_fun fun (J_1 : Probe)
                                                          (r : NSA.Obj.El (Arr ↑J_1 ↑J)) (x_1 : NSA.Obj.El ↑J_1 → HX.Obj C) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → Hom
                                                          (x (ieval r (ieval r_1 j))) (x_1 (ieval r_1 j))) (a_2 : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2)) (x_3 : (j : NSA.Obj.El ↑J_3) → Sector (x_1
                                                          (ieval r_1 (ieval r_2 j)))) (a_3 : Plot x_3) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                                          (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_3) (Plot.app (Plot.asLegal a J_3)
                                                          (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
                                                          (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app
                                                          (Plot.app (legal_lo J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3))) (Plot.app (Plot.app
                                                          (Plot.app (Plot.app (Hom.legal_preimage J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                          (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))
                                                          (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (legal_hi J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app
                                                          (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3))) (plot_proof fun (i : NSA.Obj.El ↑J_3) =>
  (fun {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : HX.Obj C} (f : Hom X Y) (b : Sector Y) => Hom.preimage_mono f b.le) (x_2 (ieval r_2 i)) (x_3 i))
set_option maxRecDepth 100000 in
theorem legal_pi : Legal (@pi G kx C) := by unfold pi; (set_option backward.isDefEq.respectTransparency false in
                                                                 let q10 := trivialSpace Unit
                                                                 let q15 := internalSpace Dyn
                                                                 let q16 := Space.prod C.zoneSpace C.zoneSpace
                                                                 let q17 := Space.prod (internalSpace Dyn) q16
                                                                 let q18 := Space.hom q15 q17
                                                                 let q23 := Space.hom q15 q16
                                                                 have q145 := fun {q126 : Obj} [q127 : Scale.Small G q126] {q128 : NSA.Obj.El q126 → HX.Obj C} (q129 : (i : NSA.Obj.El q126) → Sector (q128 i)) (q130 : Legal q128)
                                                                   (q131 : Legal q129) => have q133 := (fun (q132 : NSA.Obj.El q126) => @le G kx C (q128 q132) (q129 q132) :); have q143 := (fun (q135 : Probe) => have q141 := (fun
                                                                   (q136 : Probe) (q137 : NSA.Obj.El (Arr q136.obj q135.obj)) (q138 : NSA.Obj.El q136.obj → NSA.Obj.El q126) (q139 : Plot q138) => have q140 := (Plot.app
                                                                   (@legal_hi G kx C q136) (Plot.app (q130 q136) q139) :); (Plot.app q140 (Plot.app (q131 q136) q139) :) :); (@plot_fun q135 (fun i => NSA.Obj.El q126) (fun i x => Obj.Sub
                                                                   (q128 x)) q15 C.zoneSpace (fun i => instLawElInternalSpaceDyn q126) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (q129 i_1).hi) q141 :) :);
                                                                   (@Sub.pi_mono _ _ _ _ q127 _ _ _ q133 (fun (q134 : Probe) => q130 q134) q143 :)
                                                                 let q148 := Space.hom q10 q16
                                                                 let q151 := Space.hom q10 q148
                                                                 let q154 := Space.hom q23 q151
                                                                 let q157 := Space.hom q18 q154
                                                                 exact fun (q1 : Probe) => have q159 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) =>
                                                                   have q156 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : ∀ (j : NSA.Obj.El q6.obj), Scale.Small G (q4 (ieval q7 j))) (q9 : Plot q8) => have q153 := (fun
                                                                   (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q6.obj)) (q13 : (j : NSA.Obj.El q11.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q12 j))) → HX.Obj C) (q14 : Plot q13) =>
                                                                   have q150 := (fun (q19 : Probe) (q20 : NSA.Obj.El (Arr q19.obj q11.obj)) (q21 : (j : NSA.Obj.El q19.obj) → (i : NSA.Obj.El (q4 (ieval q7 (ieval q12
                                                                   (ieval q20 j))))) → Sector (q13 (ieval q20 j) i)) (q22 : Plot q21) => have q147 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q19.obj))
                                                                   (q26 : ∀ (j : NSA.Obj.El q24.obj), Legal (q13 (ieval q20 (ieval q25 j)))) (q27 : Plot q26) => have q124 := (fun (q105 : Probe) (q106 : NSA.Obj.El (Arr q105.obj q24.obj))
                                                                   (q107 : ∀ (j : NSA.Obj.El q105.obj), Legal (q21 (ieval q25 (ieval q106 j)))) (q108 : NSA.Obj.El q105.obj) => have q109 := (q8 (ieval q12 (ieval q20 (ieval q25
                                                                   (ieval q106 q108)))) :); have q112 := (fun (q110 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q106 q108))))))) => @le G kx C (q13 (ieval q20 (ieval q25
                                                                   (ieval q106 q108))) q110) (q21 (ieval q25 (ieval q106 q108)) q110) :); have q122 := (fun (q114 : Probe) => have q120 := (fun (q115 : Probe) (q116 : NSA.Obj.El
                                                                   (Arr q115.obj q114.obj)) (q117 : NSA.Obj.El q115.obj → NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q106 q108))))))) (q118 : Plot q117) =>
                                                                   have q119 := (Plot.app (@legal_hi G kx C q115) (Plot.app (q26 (ieval q106 q108) q115) q118) :); (Plot.app q119 (Plot.app (q107 q108 q115) q118) :) :); (@plot_fun q114
                                                                   (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q106 q108))))))) (fun i x => Obj.Sub (q13 (ieval q20 (ieval q25
                                                                   (ieval q106 q108))) x)) q15 C.zoneSpace (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q106 q108))))))) (fun i x =>
                                                                   Sub.instLawZoneSpace) (fun i i_1 => (q21 (ieval q25 (ieval q106 q108)) i_1).hi) q120 :) :); (@Sub.pi_mono _ _ _ _ q109 _ _ _ q112 (fun (q113 : Probe) => q26
                                                                   (ieval q106 q108) q113) q122 :) :); have q125 : (∀ (q28 : Probe) (q29 : NSA.Obj.El (Arr q28.obj q24.obj)) (q30 : ∀ (j : NSA.Obj.El q28.obj), Legal (α := (i : NSA.Obj.El (q4
                                                                                                         (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q29 j))))))) → Sector (q13 (ieval q20 (ieval q25 (ieval q29 j))) i)) (q21 (ieval q25
                                                                                                         (ieval q29 j)))), Plot (α := fun (i : NSA.Obj.El q28.obj) => Legal (α := (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20
                                                                                                         (ieval q25 (ieval q29 i))))))) → Sector (q13 (ieval q20 (ieval q25 (ieval q29 i))) i_1)) (q21 (ieval q25 (ieval q29 i))))
                                                                                                         (S := q10) q30 → Plot (α := fun (i : NSA.Obj.El q28.obj) => Sector (G := G) (κ := kx) (C := C) (Obj.pi (I := q4 (ieval q7 (ieval q12
                                                                                                         (ieval q20 (ieval q25 (ieval q29 i)))))) fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q29 i))))))) =>
                                                                                                         q13 (ieval q20 (ieval q25 (ieval q29 i))) i_1)) (S := q16) fun (i : NSA.Obj.El q28.obj) =>
                                                                                                         { lo := Sub.pi fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q29 i))))))) => (q21 (ieval q25
                                                                                                             (ieval q29 i)) i_1).lo, hi := Sub.pi fun (i_1 : NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q29 i))))))) =>
                                                                                                             (q21 (ieval q25 (ieval q29 i)) i_1).hi, le := (fun (i : NSA.Obj.El q28.obj) => q124 q28 q29 q30 i) i }) := (fun (q28 : Probe)
                                                                   (q29 : NSA.Obj.El (Arr q28.obj q24.obj)) (q30 : ∀ (j : NSA.Obj.El q28.obj), Legal (q21 (ieval q25 (ieval q29 j)))) (q31 : Plot q30) => have q32 := (Plot.app
                                                                   (@legal_ieval_const q28.obj q24.obj q29 q28) (plot_id q28) :); have q33 := (Plot.app (@legal_ieval_const q24.obj q19.obj q25 q28) q32 :); have q34 := (Plot.app
                                                                   (@legal_ieval_const q19.obj q11.obj q20 q28) q33 :); have q35 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q28) q34 :); have q36 := (Plot.app
                                                                   (@legal_ieval_const q6.obj q2.obj q7 q28) q35 :); have q37 := (Plot.app (@Obj.legal_pi G kx C q28) (Plot.app (Plot.asLegal q5 q28) q36) :); have q40 := (fun
                                                                   (q38 : NSA.Obj.El q28.obj) => q8 (ieval q12 (ieval q20 (ieval q25 (ieval q29 q38)))) :); have q41 := (@Plot.app _ _ _ _ _ _ _ _ q37 q40 (@plot_proof q28 _ q40) :);
                                                                   have q51 := (fun (q42 : Probe) (q43 : NSA.Obj.El (Arr q42.obj q28.obj)) (q44 : (j : NSA.Obj.El q42.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25
                                                                   (ieval q29 (ieval q43 j)))))))) (q45 : Plot q44) => have q46 := (Plot.app (@legal_ieval_const q42.obj q28.obj q43 q42) (plot_id q42) :); have q47 := (Plot.app
                                                                   (@legal_ieval_const q28.obj q24.obj q29 q42) q46 :); have q48 := (Plot.app (@legal_ieval_const q24.obj q19.obj q25 q42) q47 :); have q49 := (Plot.app
                                                                   (@legal_ieval_const q19.obj q11.obj q20 q42) q48 :); (Plot.app (Plot.app (Plot.asLegal q14 q42) q49) q45 :) :); let q52 := (fun i => NSA.Obj.El (q4 (ieval q7 (ieval q12
                                                                   (ieval q20 (ieval q25 (ieval q29 i)))))) :); have q53 := (@plot_fun q28 q52 (fun i x => HX.Obj C) q15 q17 (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12
                                                                   (ieval q20 (ieval q25 (ieval q29 i))))))) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i i_1 => q13 (ieval q20 (ieval q25 (ieval q29 i))) i_1) q51 :);
                                                                   have q54 := (Plot.app (@legal_mk G kx C q28) (Plot.app q41 q53) :); have q55 := (Plot.app (@Sub.legal_pi G kx C q28) (Plot.app (Plot.asLegal q5 q28) q36) :);
                                                                   have q56 := (@Plot.app _ _ _ _ _ _ _ _ q55 q40 (@plot_proof q28 _ q40) :); have q57 := (Plot.app q56 (Plot.app (Plot.asLegal q14 q28) q34) :); have q69 := (fun (q58 : Probe)
                                                                   (q59 : NSA.Obj.El (Arr q58.obj q28.obj)) (q60 : (j : NSA.Obj.El q58.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q29 (ieval q59 j))))))))
                                                                   (q61 : Plot q60) => have q62 := (Plot.app (@legal_ieval_const q58.obj q28.obj q59 q58) (plot_id q58) :); have q63 := (Plot.app
                                                                   (@legal_ieval_const q28.obj q24.obj q29 q58) q62 :); have q64 := (Plot.app (@legal_ieval_const q24.obj q19.obj q25 q58) q63 :); have q65 := (Plot.app
                                                                   (@legal_ieval_const q19.obj q11.obj q20 q58) q64 :); have q66 := (Plot.app (Plot.app (Plot.asLegal q14 q58) q65) q61 :); have q67 := (Plot.app (Plot.app
                                                                   (Plot.asLegal q22 q58) q64) q61 :); (Plot.app (Plot.app (@legal_lo G kx C q58) q66) q67 :) :); let q70 := (fun i x => Obj.Sub (q13 (ieval q20 (ieval q25
                                                                   (ieval q29 i))) x) :); have q71 := (@plot_fun q28 q52 q70 q15 C.zoneSpace (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25
                                                                   (ieval q29 i))))))) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (q21 (ieval q25 (ieval q29 i)) i_1).lo) q69 :); have q83 := (fun (q72 : Probe) (q73 : NSA.Obj.El
                                                                   (Arr q72.obj q28.obj)) (q74 : (j : NSA.Obj.El q72.obj) → NSA.Obj.El (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q29 (ieval q73 j)))))))) (q75 : Plot q74) =>
                                                                   have q76 := (Plot.app (@legal_ieval_const q72.obj q28.obj q73 q72) (plot_id q72) :); have q77 := (Plot.app (@legal_ieval_const q28.obj q24.obj q29 q72) q76 :);
                                                                   have q78 := (Plot.app (@legal_ieval_const q24.obj q19.obj q25 q72) q77 :); have q79 := (Plot.app (@legal_ieval_const q19.obj q11.obj q20 q72) q78 :); have q80 := (Plot.app
                                                                   (Plot.app (Plot.asLegal q14 q72) q79) q75 :); have q81 := (Plot.app (Plot.app (Plot.asLegal q22 q72) q78) q75 :); (Plot.app (Plot.app (@legal_hi G kx C q72) q80) q81 :) :);
                                                                   have q84 := (@plot_fun q28 q52 q70 q15 C.zoneSpace (fun i => instLawElInternalSpaceDyn (q4 (ieval q7 (ieval q12 (ieval q20 (ieval q25 (ieval q29 i))))))) (fun i x =>
                                                                   Sub.instLawZoneSpace) (fun i i_1 => (q21 (ieval q25 (ieval q29 i)) i_1).hi) q83 :); have q85 := (Plot.app (Plot.app q54 (Plot.app q57 q71)) (Plot.app q57 q84) :);
                                                                   have q103 : (∀ (q86 : NSA.Obj.El q28.obj), (Sub.pi fun i => (q21 (ieval q25 (ieval q29 q86)) i).lo) ≤ Sub.pi fun i => (q21 (ieval q25 (ieval q29 q86)) i).hi) := (fun
                                                                   (q86 : NSA.Obj.El q28.obj) => let q87 := (ieval q20 (ieval q25 (ieval q29 q86)) :); let q89 := (q4 (ieval q7 (ieval q12 q87)) :); have q91 := (fun (q88 : NSA.Obj.El q89) =>
                                                                   @le G kx C (q13 q87 q88) (q21 (ieval q25 (ieval q29 q86)) q88) :); have q101 := (fun (q93 : Probe) => have q99 := (fun (q94 : Probe) (q95 : NSA.Obj.El (Arr q94.obj q93.obj))
                                                                   (q96 : NSA.Obj.El q94.obj → NSA.Obj.El q89) (q97 : Plot q96) => have q98 := (Plot.app (@legal_hi G kx C q94) (Plot.app (q26 (ieval q29 q86) q94) q97) :); (Plot.app q98
                                                                   (Plot.app (q30 q86 q94) q97) :) :); (@plot_fun q93 (fun i => NSA.Obj.El q89) (fun i x => Obj.Sub (q13 q87 x)) q15 C.zoneSpace (fun i => instLawElInternalSpaceDyn q89)
                                                                   (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (q21 (ieval q25 (ieval q29 q86)) i_1).hi) q99 :) :); (@Sub.pi_mono _ _ _ _ (q8 (ieval q12 q87)) _ _ _ q91 (fun
                                                                   (q92 : Probe) => q26 (ieval q29 q86) q92) q101 :) :); (@Plot.app _ _ _ _ _ _ _ _ q85 q103 (@plot_proof q28 _ q103) :) :); (@plot_fun q24 (fun i => Legal (q21 (ieval q25 i)))
                                                                   (fun i x => Sector (Obj.pi fun i_1 => q13 (ieval q20 (ieval q25 i)) i_1)) q10 q16 (fun i => instLawTrivialSpaceUnit (Legal (q21 (ieval q25 i)))) (fun i x =>
                                                                   instLawProdZoneSpace) (fun i hu => { lo := Sub.pi fun i_1 => (q21 (ieval q25 i) i_1).lo, hi := Sub.pi fun i_1 => (q21 (ieval q25 i) i_1).hi, le := q145 (q21 (ieval q25 i))
                                                                                                          (q26 i) hu }) q125 :) :); (@plot_fun q19 (fun i => Legal (q13 (ieval q20 i))) (fun i x => Legal (q21 i) → Sector (Obj.pi fun i_1 =>
                                                                   q13 (ieval q20 i) i_1)) q10 q148 (fun i => instLawTrivialSpaceUnit (Legal (q13 (ieval q20 i)))) (fun i x => instLawForallHom) (fun i hA hu =>
                                                                   { lo := Sub.pi fun i_1 => (q21 i i_1).lo, hi := Sub.pi fun i_1 => (q21 i i_1).hi, le := q145 (q21 i) hA hu }) q147 :) :); (@plot_fun q11 (fun i => (i_1 : NSA.Obj.El (q4
                                                                   (ieval q7 (ieval q12 i)))) → Sector (q13 i i_1)) (fun i x => Legal (q13 i) → Legal x → Sector (Obj.pi fun i_1 => q13 i i_1)) q23 q151 (fun i => instLawForallHom) (fun i x =>
                                                                   instLawForallHom) (fun i u hA hu => { lo := Sub.pi fun i_1 => (u i_1).lo, hi := Sub.pi fun i_1 => (u i_1).hi, le := q145 u hA hu }) q150 :) :); (@plot_fun q6 (fun i =>
                                                                   NSA.Obj.El (q4 (ieval q7 i)) → HX.Obj C) (fun i x => (u : (i : NSA.Obj.El (q4 (ieval q7 i))) → Sector (x i)) → Legal x → Legal u → Sector (Obj.pi fun i => x i)) q18 q154
                                                                   (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i {A} u hA hu =>
                                                                   { lo := Sub.pi fun i => (u i).lo, hi := Sub.pi fun i => (u i).hi, le := q145 u hA hu }) q153 :) :); (@plot_fun q2 (fun i => Scale.Small G (q4 i)) (fun i x =>
                                                                   {A : NSA.Obj.El (q4 i) → HX.Obj C} → (u : (i : NSA.Obj.El (q4 i)) → Sector (A i)) → Legal A → Legal u → Sector (Obj.pi fun i => A i)) q10 q157 (fun i =>
                                                                   instLawTrivialSpaceUnit (Scale.Small G (q4 i))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q4 i)] {A} u hA hu =>
                                                                   { lo := Sub.pi fun i => (u i).lo, hi := Sub.pi fun i => (u i).hi, le := q145 u hA hu }) q156 :) :);
                                                                   (@plot_fun q1 (fun i => Obj) (fun i x => [inst : Scale.Small G x] → {A : NSA.Obj.El x → HX.Obj C} → (u : (i : NSA.Obj.El x) → Sector (A i)) → Legal A → Legal u → Sector
                                                                      (Obj.pi fun i => A i)) (internalSpace Dyn) (Space.hom q10 q157) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom)
                                                                      (fun i {I} [Scale.Small G I] {A} u hA hu => { lo := Sub.pi fun i => (u i).lo, hi := Sub.pi fun i => (u i).hi, le := q145 u hA hu }) q159 :))
set_option maxRecDepth 100000 in
theorem legal_pow : Legal (@pow G kx C) := by unfold pow; (set_option backward.isDefEq.respectTransparency false in
                                                                    let q6 := Space.prod C.zoneSpace C.zoneSpace
                                                                    let q7 := Space.prod (internalSpace Dyn) q6
                                                                    let q29 := internalSpace Dyn
                                                                    have q83 := fun {q73 : HX.Obj C} (q74 : Obj) (q75 : Probe) => have q81 := (fun (q76 : Probe) (q77 : NSA.Obj.El (Arr q76.obj q75.obj))
                                                                      (q78 : NSA.Obj.El q76.obj → NSA.Obj.El q74) (q79 : Plot q78) => @legal_auto _ _ _ (@Obj.instAllLegal G kx C) q73 q76 :);
                                                                      (@plot_fun q75 (fun i => NSA.Obj.El q74) (fun i x => HX.Obj C) q29 q7 (fun i => instLawElInternalSpaceDyn q74) (fun i x => instLawProdInternalSpaceDynZoneSpace)
                                                                         (fun i x => q73) q81 :)
                                                                    have q95 := fun {q84 : HX.Obj C} (q85 : Sector q84) (q86 : Obj) (q87 : Probe) => have q93 := (fun (q88 : Probe) (q89 : NSA.Obj.El (Arr q88.obj q87.obj))
                                                                      (q90 : NSA.Obj.El q88.obj → NSA.Obj.El q86) (q91 : Plot q90) => @legal_auto _ _ _ (@instAllLegal G kx C q84) q85 q88 :);
                                                                      (@plot_fun q87 (fun i => NSA.Obj.El q86) (fun i x => Sector q84) q29 q6 (fun i => instLawElInternalSpaceDyn q86) (fun i x => instLawProdZoneSpace) (fun i x => q85) q93 :)
                                                                    let q98 := Space.hom (trivialSpace Unit) q6
                                                                    let q101 := Space.hom (internalSpace Dyn) q98
                                                                    exact fun (q1 : Probe) => have q103 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q100 := (fun
                                                                      (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : (j : NSA.Obj.El q8.obj) → Sector (q4 (ieval q9 j))) (q11 : Plot q10) => have q97 := (fun (q12 : Probe)
                                                                      (q13 : NSA.Obj.El (Arr q12.obj q8.obj)) (q14 : NSA.Obj.El.{3} (Probe.obj q12) → Obj.{0}) (q15 : Plot q14) => have q72 := (fun (q16 : Probe) (q17 : NSA.Obj.El
                                                                      (Arr q16.obj q12.obj)) (q18 : ∀ (j : NSA.Obj.El q16.obj), Scale.Small G (q14 (ieval q17 j))) (q19 : Plot q18) => have q20 := (Plot.app
                                                                      (@legal_ieval_const q16.obj q12.obj q17 q16) (plot_id q16) :); have q21 := (Plot.app (@legal_pi G kx C q16) (Plot.app (Plot.asLegal q15 q16) q20) :);
                                                                      have q23 := (plot_proof (fun (q22 : NSA.Obj.El q16.obj) => q18 q22) :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun (q22 : NSA.Obj.El q16.obj) => q18 q22) q23 :);
                                                                      have q34 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q16.obj)) (q27 : (j : NSA.Obj.El q25.obj) → NSA.Obj.El (q14 (ieval q17 (ieval q26 j)))) (q28 : Plot q27) =>
                                                                      have q30 := (Plot.app (@legal_ieval_const q25.obj q16.obj q26 q25) (plot_id q25) :); have q31 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q25) q30 :);
                                                                      have q32 := (Plot.app (@legal_ieval_const q12.obj q8.obj q13 q25) q31 :); have q33 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q25) q32 :); (Plot.app
                                                                      (Plot.asLegal q5 q25) q33 :) :); have q35 := (@plot_fun q16 (fun i => NSA.Obj.El (q14 (ieval q17 i))) (fun i x => HX.Obj C) q29 q7 (fun i => instLawElInternalSpaceDyn
                                                                      (q14 (ieval q17 i))) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => q4 (ieval q9 (ieval q13 (ieval q17 i)))) q34 :); have q43 := (fun (q36 : Probe)
                                                                      (q37 : NSA.Obj.El (Arr q36.obj q16.obj)) (q38 : (j : NSA.Obj.El q36.obj) → NSA.Obj.El (q14 (ieval q17 (ieval q37 j)))) (q39 : Plot q38) => have q40 := (Plot.app
                                                                      (@legal_ieval_const q36.obj q16.obj q37 q36) (plot_id q36) :); have q41 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q36) q40 :); have q42 := (Plot.app
                                                                      (@legal_ieval_const q12.obj q8.obj q13 q36) q41 :); (Plot.app (Plot.asLegal q11 q36) q42 :) :); have q44 := (@plot_fun q16 (fun i => NSA.Obj.El (q14 (ieval q17 i)))
                                                                      (fun i x => Sector (q4 (ieval q9 (ieval q13 (ieval q17 i))))) q29 q6 (fun i => instLawElInternalSpaceDyn (q14 (ieval q17 i))) (fun i x => instLawProdZoneSpace)
                                                                      (fun i x => q10 (ieval q13 (ieval q17 i))) q43 :); have q56 : (∀ (q45 : NSA.Obj.El q16.obj) (q46 : Probe), Plot fun (i : NSA.Obj.El q46.obj) (x : NSA.Obj.El (q14
                                                                                                                           (ieval q17 q45))) => q4 (ieval q9 (ieval q13 (ieval q17 q45)))) := (fun (q45 : NSA.Obj.El q16.obj) => let q50 := (q14
                                                                      (ieval q17 q45) :); (fun (q46 : Probe) => have q53 := (fun (q47 : Probe) (q48 : NSA.Obj.El (Arr q47.obj q46.obj)) (q49 : NSA.Obj.El q47.obj → NSA.Obj.El q50)
                                                                      (q51 : Plot q49) => @legal_auto _ _ _ (@Obj.instAllLegal G kx C) (q4 (ieval q9 (ieval q13 (ieval q17 q45)))) q47 :); (@plot_fun q46 (fun i => NSA.Obj.El q50) (fun i x =>
                                                                      HX.Obj C) q29 q7 (fun i => instLawElInternalSpaceDyn q50) (fun i x => instLawProdInternalSpaceDynZoneSpace) (fun i x => q4 (ieval q9 (ieval q13
                                                                      (ieval q17 q45)))) q53 :) :) :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q24 q35) q44) q56 (@plot_proof q16 _ q56) :);
                                                                      have q70 : (∀ (q58 : NSA.Obj.El q16.obj) (q59 : Probe), Plot fun (i : NSA.Obj.El q59.obj) (x : NSA.Obj.El (q14 (ieval q17 q58))) => q10 (ieval q13
                                                                        (ieval q17 q58))) := (fun (q58 : NSA.Obj.El q16.obj) => let q63 := (q14 (ieval q17 q58) :); let q65 := (ieval q13 (ieval q17 q58) :); (fun (q59 : Probe) =>
                                                                      have q67 := (fun (q60 : Probe) (q61 : NSA.Obj.El (Arr q60.obj q59.obj)) (q62 : NSA.Obj.El q60.obj → NSA.Obj.El q63) (q64 : Plot q62) => @legal_auto _ _ _
                                                                      (@instAllLegal G kx C (q4 (ieval q9 q65))) (q10 q65) q60 :); (@plot_fun q59 (fun i => NSA.Obj.El q63) (fun i x => Sector (q4 (ieval q9 q65))) q29 q6 (fun i =>
                                                                      instLawElInternalSpaceDyn q63) (fun i x => instLawProdZoneSpace) (fun i x => q10 q65) q67 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q57 q70 (@plot_proof q16 _ q70) :) :);
                                                                      (@plot_fun q12 (fun i => Scale.Small G (q14 i)) (fun (i : NSA.Obj.El q12.obj) (x : Scale.Small G (q14 i)) => Sector (Obj.pi fun (i_1 : NSA.Obj.El (q14 i)) => q4 (ieval q9
                                                                      (ieval q13 i)))) (trivialSpace Unit) q6 (fun i => instLawTrivialSpaceUnit (Scale.Small G (q14 i))) (fun i x => instLawProdZoneSpace) (fun i [Scale.Small G (q14 i)] => pi
                                                                      (fun x => q10 (ieval q13 i)) (q83 (q14 i)) (q95 (q10 (ieval q13 i)) (q14 i))) q72 :) :); (@plot_fun q8 (fun i => Obj) (fun (i : NSA.Obj.El q8.obj) (x : Obj) =>
                                                                      [inst : Scale.Small G x] → Sector (Obj.pi fun (i_1 : NSA.Obj.El x) => q4 (ieval q9 i))) (internalSpace Dyn) q98 (fun i => instLawElInternalSpaceDyn
                                                                      (GermKit.U.standard Type)) (fun i x => instLawForallHom) (fun i I [Scale.Small G I] => pi (fun x => q10 i) (q83 I) (q95 (q10 i) I)) q97 :) :); (@plot_fun q2 (fun i =>
                                                                      Sector (q4 i)) (fun (i : NSA.Obj.El q2.obj) (x : Sector (q4 i)) => (I : Obj) → [inst : Scale.Small G I] → Sector (Obj.pi fun (i_1 : NSA.Obj.El I) => q4 i)) q6 q101
                                                                      (fun i => instLawProdZoneSpace) (fun i x => instLawForallHom) (fun i a I [Scale.Small G I] => pi (fun x => a) (q83 I) (q95 a I)) q100 :) :);
                                                                      (@plot_fun q1 (fun i => HX.Obj C) (fun (i : NSA.Obj.El q1.obj) (x : HX.Obj C) => Sector x → (I : Obj) → [inst : Scale.Small G I] → Sector (Obj.pi fun
                                                                         (i : NSA.Obj.El I) => x)) q7 (Space.hom q6 q101) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {X} a I [Scale.Small G I] => pi
                                                                         (fun x => a) (q83 I) (q95 a I)) q103 :))
theorem legal_fragment : Legal (@fragment G kx C) := by unfold fragment; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → Obj) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El
                                                          (Arr ↑J_1 ↑J)) (x_1 : ∀ (j : NSA.Obj.El ↑J_1), Scale.Small G (x (ieval r j))) (a_1 : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1))
                                                          (x_2 : (j : NSA.Obj.El ↑J_2) → NSA.Obj.El (x (ieval r (ieval r_1 j))) → HX.Obj C) (a_2 : Plot x_2) => plot_fun fun (J_3 : Probe) (r_2 : NSA.Obj.El (Arr ↑J_3 ↑J_2))
                                                          (x_3 : (j : NSA.Obj.El ↑J_3) → Sector (Obj.pi fun (i : NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 j))))) => x_2 (ieval r_2 j) i)) (a_3 : Plot x_3) => plot_fun fun (J_4 : Probe)
                                                          (r_3 : NSA.Obj.El (Arr ↑J_4 ↑J_3)) (x_4 : (j : NSA.Obj.El ↑J_4) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j)))))) (a_4 : Plot x_4) => Plot.app (Plot.app (Plot.app
  (Plot.app (legal_mk J_4) (Plot.app (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (Sub.legal_fragment J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof
  fun (i : NSA.Obj.El ↑J_4) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (legal_lo J_4)
  (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4))))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El (Arr ↑J_5 ↑J_4)) (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x (ieval r (ieval r_1
  (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (a : Plot x_5) => Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a)))
  (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Sub.legal_fragment J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4)
  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (Plot.app
  (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.app (legal_hi J_4) (Plot.app (Plot.app (Plot.app (Obj.legal_pi J_4) (Plot.app
                                                                   (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
                                                                     (plot_id J_4))))))) (plot_proof fun (i : NSA.Obj.El ↑J_4) => x_1 (ieval r_1 (ieval r_2 (ieval r_3 i))))) (plot_fun fun (J_5 : Probe) (r_4 : NSA.Obj.El (Arr ↑J_5 ↑J_4)) (x_5 : (j : NSA.Obj.El ↑J_5) → NSA.Obj.El (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (a : Plot x_5) => Plot.app (Plot.app (Plot.asLegal a_2 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))) a))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) a_4)) (plot_proof fun (i : NSA.Obj.El ↑J_4) => (fun {G : Scale} {kx : Sig G} {C : HX G kx} {I : Obj} [Scale.Small G I] {A : NSA.Obj.El I → HX.Obj C} (a : Sector (Obj.pi fun (i : NSA.Obj.El I) => A i)) (i : NSA.Obj.El I) => Sub.fragment_mono a.le i) (x_3 (ieval r_3 i)) (x_4 i))

@[simp] theorem lo_image (f : X ⟶ₕ Y) (a : X.Sector) : (image f a).lo = f.image a.lo := rfl
@[simp] theorem lo_preimage (f : X ⟶ₕ Y) (b : Y.Sector) :
    (preimage f b).lo = f.preimage b.lo := rfl
@[simp] theorem lo_pi (u : ∀ i, (A i).Sector) (hA hu) :
    (pi u hA hu).lo = Sub.pi (fun i => (u i).lo) := rfl
@[simp] theorem lo_pow (a : X.Sector) :
    (a.pow I).lo = a.lo.pow I := rfl

@[simp] theorem hi_image (f : X ⟶ₕ Y) (a : X.Sector) : (image f a).hi = f.image a.hi := rfl
@[simp] theorem hi_preimage (f : X ⟶ₕ Y) (b : Y.Sector) :
    (preimage f b).hi = f.preimage b.hi := rfl
@[simp] theorem hi_pi (u : ∀ i, (A i).Sector) (hA hu) :
    (pi u hA hu).hi = Sub.pi (fun i => (u i).hi) := rfl
@[simp] theorem hi_pow (a : X.Sector) :
    (a.pow I).hi = a.hi.pow I := rfl

theorem image_mono (f : X ⟶ₕ Y) : Monotone (image f) :=
  fun _ _ h => ⟨f.image_mono h.1,f.image_mono h.2⟩

theorem image_le {f : X ⟶ₕ Y} {a : X.Sector} {b : Y.Sector} :
    image f a ≤ b ↔ a ≤ preimage f b :=
  and_congr Hom.image_le Hom.image_le

theorem pi_mono {u v : ∀ i, (A i).Sector} (h : ∀ i, u i ≤ v i)
    (hA : Legal A) (hu : Legal u) (hv : Legal v) :
    pi u hA hu ≤ pi v hA hv :=
  ⟨Sub.pi_mono (hA := by exact fun I => hA I) (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_lo J) (Plot.app (hA J) a)) (Plot.app (hv J) a)) (fun i => (h i).1),Sub.pi_mono (hA := by exact fun I => hA I)
    (hV := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (legal_hi J) (Plot.app (hA J) a)) (Plot.app (hv J) a)) (fun i => (h i).2)⟩

theorem pow_mono {a b : X.Sector} (h : a ≤ b) : a.pow I ≤ b.pow I :=
  pi_mono (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto X J) (hu := by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto a J) (hv := by exact fun I_1 => plot_fun fun J r x a => legal_auto b J) (fun _ => h)

/-- Both component dimensions. -/
def mass (a : X.Sector) : G.R := a.lo.dim + a.hi.dim

/-- Pair leak measuring failure of componentwise inclusion (`a ≤ b`). -/
def totalLeak (a b : X.Sector) : G.R := a.lo.leak b.lo + a.hi.leak b.hi

theorem legal_mass : Legal (@mass G kx C) := by unfold mass; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (Sub.legal_dim J_1) (Plot.app
                                                  (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_lo J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                                                  (plot_id J_1)))) a_1))) (Plot.app (Plot.app (Sub.legal_dim J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app (Plot.app (legal_hi J_1)
  (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1))
theorem legal_totalLeak : Legal (@totalLeak G kx C) := by unfold totalLeak; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Scale.legal_add J_2) (Plot.app (Plot.app
                                                            (Plot.app (Sub.legal_leak J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app
                                                            (legal_lo J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                            (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_lo J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                                            (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2))) (Plot.app (Plot.app (Plot.app (Sub.legal_leak J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
  (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_hi J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2)
  (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_hi J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2))

variable (a b c : X.Sector)

@[simp] theorem mass_bot : (⊥ : X.Sector).mass = 0 := by simp [mass]
@[simp] theorem mass_top : (⊤ : X.Sector).mass = 2 * X.dim := by simp [mass,two_mul]

theorem mass_nonneg : 0 ≤ a.mass := add_nonneg a.lo.dim_nonneg a.hi.dim_nonneg

theorem mass_mono {a b : X.Sector} (h : a ≤ b) : a.mass ≤ b.mass :=
  add_le_add (Sub.dim_mono h.1) (Sub.dim_mono h.2)

theorem mass_le : a.mass ≤ 2 * X.dim := (mass_mono le_top).trans_eq mass_top

theorem totalLeak_nonneg : 0 ≤ a.totalLeak b :=
  add_nonneg (Sub.leak_nonneg ..) (Sub.leak_nonneg ..)

theorem totalLeak_inf : a.totalLeak b = a.mass - (a ⊓ b).mass := by
  simp only [totalLeak,mass,Sub.leak,lo_inf,hi_inf]
  ring

theorem totalLeak_sup : a.totalLeak b = (a ⊔ b).mass - b.mass := by
  simp only [totalLeak,mass,Sub.leak_eq,lo_sup,hi_sup]
  ring

theorem totalLeak_flip : a.totalLeak b = b.totalLeak a + a.mass - b.mass := by
  rw [totalLeak_inf, totalLeak_inf, inf_comm]; ring

theorem totalLeak_image (f : X ⟶ₕ Y) (d : Y.Sector) :
    (image f a).totalLeak d = a.totalLeak (preimage f d) := by
  simp [totalLeak,Hom.leak_image]

theorem totalLeak_triangle :
    a.totalLeak c ≤ a.totalLeak b + b.totalLeak c := by
  unfold totalLeak; rw [add_add_add_comm (a.lo.leak b.lo)]
  exact add_le_add (Sub.leak_triangle ..) (Sub.leak_triangle ..)

theorem through_bound : (a.through b).obj.dim ≤ b.totalLeak a := by
  rw [through_dim]
  exact le_trans (Sub.leak_anti_right _ a.le)
    (le_add_of_nonneg_right (Sub.leak_nonneg ..))
