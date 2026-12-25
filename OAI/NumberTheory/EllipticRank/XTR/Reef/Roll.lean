-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Side
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Splice

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

def Tight (t : V.Sector) :=
  ∀ (x y : V.Flag) r, (t.see x).excess (t.see y) r ≤ x.excess y r

section
variable (g : Bins G) (p : V.Flag) (i : g.Row)

theorem row_tight (q) : Tight (g.part q p i) := by
  intro x y r
  apply le_trans _ (Slices.excess (g.slices q p) x y r)
  refine Scale.single_le_sum (f := fun j => ((g.part q p j).see x).excess ((g.part q p j).see y) r)
    (by exact fun I => plot_fun fun J r_1 x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_excess J) (Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J)
          (legal_auto V J)) (legal_auto q J)) (legal_auto p J)) a))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J) (legal_auto V J)) (legal_auto q J))
          (legal_auto p J)) a)) (legal_auto x J))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J) (legal_auto V J)) (legal_auto q J)) (legal_auto p J)) a))
          (legal_auto y J))) (legal_auto r J)) (fun _ => Flag.excess_nonneg ..) i

theorem row_bill (a b c d : V.Flag) :
    ravg (fun q => ((g.part q p i).see a).quadGap ((g.part q p i).see b)
      ((g.part q p i).see c) ((g.part q p i).see d)) ≤
      a.quadGap b c d + g.loss a c p + g.loss b d p := by
  unfold Bins.loss; (suffices q0 : ∀ (i_1 : NSA.Obj.El (Bins.Shift g)), Flag.quadGap (Sector.see (Bins.part g i_1 p i) a) (Sector.see (Bins.part g i_1 p i) b) (Sector.see (Bins.part g i_1 p i) c) (Sector.see
                       (Bins.part g i_1 p i) d) ≤ Flag.quadGap a b c d + Slices.loss (Bins.slices g i_1 p) a c + Slices.loss (Bins.slices g i_1 p) b d from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q3 := Bins.Shift g
                        have q18 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Sector.legal_obj G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app
                          (@Bins.legal_part G κ C g q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) p q1 :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                          (Bins.Row g)) i q1 :); have q9 := (Plot.app q5 (Plot.app (Plot.app (Plot.app q6 q4) q7) q8) :); have q10 := (Plot.app (@Sector.legal_see G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :);
                          have q11 := (Plot.app q10 (Plot.app (Plot.app (Plot.app q6 q4) q7) q8) :); have q12 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) a q1 :); have q13 := (Plot.app (Plot.app (@Flag.legal_quadGap G κ C q1) q9)
                          (Plot.app q11 q12) :); have q14 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) b q1 :); have q15 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) c q1 :); have q16 := (Plot.app (Plot.app q13
                          (Plot.app q11 q14)) (Plot.app q11 q15) :); have q17 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) d q1 :); (Plot.app q16 (Plot.app q11 q17) :)
                        let q19 : (Space.{1}) := Space.witness (internalSpace Dyn)
                        have q20 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q19 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.quadGap (Sector.see
                          (Bins.part g i_1 p i) a) (Sector.see (Bins.part g i_1 p i) b) (Sector.see (Bins.part g i_1 p i) c) (Sector.see (Bins.part g i_1 p i) d)) q18
                        have q21 := instHFiniteHFin g.k
                        have q22 := @Bins.instNonemptyElShift G g
                        let q23 := HDist.measure (HDist.unif q3)
                        have q24 := @Scale.Small.testable _ _ (@Bins.instSmallShift G g)
                        have q25 := @HMeasure.slim_of_testable _ q23 q24
                        have q26 := @instModMassMeasure q3 G (HDist.unif q3)
                        have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q23) (fun i_1 => Flag.quadGap (Sector.see (Bins.part g i_1 p i) a) (Sector.see (Bins.part g i_1 p i) b) (Sector.see
                          (Bins.part g i_1 p i) c) (Sector.see (Bins.part g i_1 p i) d)) q20
                        have q28 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q25) (Flag.quadGap a b c d) rfl
                        have q43 := fun (q29 : Probe) (q30 : NSA.Obj.El q29.obj → NSA.Obj.El q3) (q31 : Plot q30) => have q32 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q29 :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                          (fixed ℕ)) (g.n + 1) q29 :); have q34 := (Plot.app (Plot.app (@Slices.legal_loss G κ C q29) q32) q33 :); have q36 := (fun (q35 : NSA.Obj.El q29.obj) => @Bins.instSmallRow G g :);
                          have q37 := (@Plot.app _ _ _ _ _ _ _ _ q34 q36 (@plot_proof q29 _ q36) :); have q38 := (Plot.app (Plot.app (@Bins.legal_slices G κ C g q29) q32) q31 :); have q39 := (@legal_auto _ _ _
                          (@Flag.instAllLegal G κ C V) p q29 :); have q40 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) a q29 :); have q41 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) c q29 :);
                          (Plot.app (Plot.app (Plot.app q37 (Plot.app q38 q39)) q40) q41 :)
                        have q44 := @Bins.instSmallRow G g
                        have q45 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q19 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Slices.loss (Bins.slices g i p) a c) q43
                        have q46 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q23) (fun i => Slices.loss (Bins.slices g i p) a c) q45
                        have q60 := fun (q47 : Probe) (q48 : NSA.Obj.El q47.obj → NSA.Obj.El q3) (q49 : Plot q48) => have q50 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q47 :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                          (fixed ℕ)) (g.n + 1) q47 :); have q52 := (Plot.app (Plot.app (@Slices.legal_loss G κ C q47) q50) q51 :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q52 (fun (q53 : NSA.Obj.El q47.obj) => q44) (@plot_proof q47 _ (fun
                          (q53 : NSA.Obj.El q47.obj) => q44)) :); have q55 := (Plot.app (Plot.app (@Bins.legal_slices G κ C g q47) q50) q49 :); have q56 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) p q47 :);
                          have q57 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) b q47 :); have q58 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) d q47 :); (Plot.app (Plot.app (Plot.app q54 (Plot.app q55 q56)) q57) q58 :)
                        have q61 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q19 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Slices.loss (Bins.slices g i p) b d) q60
                        have q62 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q23) (fun i => Slices.loss (Bins.slices g i p) b d) q61
                        have q63 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ (@instSupportSupp q3 q23)
                        have q64 := @Scale.instIsStrictOrderedRingR G
                        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q27 (Sums.add _ (Sums.add _ q28 q46) q62) True.intro q0)); intro q
  refine le_trans ?_ (le_trans (Slices.sum_quadGap (g.slices q p) a b c d).le ?_)
  · exact Scale.single_le_sum (f := fun j => ((g.part q p j).see a).quadGap ((g.part q p j).see b)
      ((g.part q p j).see c) ((g.part q p j).see d)) (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_quadGap J) (Plot.app (Plot.app (Sector.legal_obj J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J) (legal_auto V J)) (legal_auto q J)) (legal_auto p J)) a_1))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J) (legal_auto V J)) (legal_auto q J)) (legal_auto p J)) a_1)) (legal_auto a J))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J) (legal_auto V J)) (legal_auto q J)) (legal_auto p J)) a_1)) (legal_auto b J))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J) (legal_auto V J)) (legal_auto q J)) (legal_auto p J)) a_1)) (legal_auto c J))) (Plot.app (Plot.app (Plot.app (Sector.legal_see J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part g J) (legal_auto V J)) (legal_auto q J)) (legal_auto p J)) a_1)) (legal_auto d J))) (fun _ => Flag.quadGap_nonneg ..) i
  · let s := g.slices q p
    linarith only [s.loss_nonneg a b,s.loss_nonneg b c,s.loss_nonneg c d,s.loss_nonneg d a]
end

theorem sector_dim (t : V.Sector) : t.obj.dim ≤ V.dim := by
  rw [Sector.dim_obj]
  exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (Sub.dim_le _) (Sub.dim_nonneg _))


variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

def wt (t : V.Sector) := t.obj.dim
def tick (X : Board A V) (i : A) (t : V.Sector) :=
  ravg (fun x => e (t.see (X {i} x)) (t.see (X ∅ x)))

def rock (X : Board A V) (a b c d) (t : V.Sector) :=
  ravg (fun x => (t.see (X a x)).quadGap (t.see (X b x)) (t.see (X c x)) (t.see (X d x)))

theorem legal_wt : Legal (@wt G κ C) := by unfold wt; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (legal_dim J_1) (Plot.app (Plot.app (Sector.legal_obj J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1)))) a_1)
theorem legal_tick : Legal (tick (V:=V) (A:=A)) := by unfold tick; (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1
                                                                    let q6 := internalSpace Dyn
                                                                    have q17 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                                    have q18 := @Scale.instSmallProdObj _ _ _ q17 instSmallRootSheet
                                                                    have q19 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                                    have q20 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q19)
                                                                    have q21 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q18 q20)
                                                                    have q25 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                                                                    have q26 := @instHFiniteProdObj _ _ q25 (instHFiniteHFin extent)
                                                                    have q27 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                                                                    have q28 := @instHFiniteOfTestable _ (@instTestableOfAir _ q27)
                                                                    have q29 := @instHFiniteArr _ _ q28 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                                    have q48 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                    let q53 : (NSA.Obj.El (HFinset A)) := ∅
                                                                    let q57 := Space.witness q6
                                                                    have q60 := @instHFiniteArr _ _ q26 q29
                                                                    have q61 := @tape_nonempty A Reed
                                                                    let q64 := Space.hom (Space.prod C.zoneSpace C.zoneSpace) q57
                                                                    exact fun (q1 : Probe) => have q66 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Board A V) (q5 : Plot q4) => have q63 := (fun
                                                                      (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El A) (q10 : Plot q9) => have q59 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                      (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Sector V) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type))
                                                                      (Sea A) q11 :); have q22 := (plot_proof (fun (q16 : NSA.Obj.El q11.obj) => q21) :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q11) q15) (fun
                                                                      (q16 : NSA.Obj.El q11.obj) => q21) q22 :); have q30 := (fun (q24 : NSA.Obj.El q11.obj) => @instHFiniteArr _ _ q26 q29 :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q23 q30
                                                                      (plot_proof q30) :); have q33 := (fun (q32 : NSA.Obj.El q11.obj) => @tape_nonempty A Reed :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ q31 q33 (plot_proof q33) :);
                                                                      have q56 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q11.obj)) (q37 : NSA.Obj.El q35.obj → NSA.Obj.El (Sea A)) (q38 : Plot q37) => have q39 := (@legal_auto _ _ _
                                                                      (@Obj.instAllLegal G κ C) V q35 :); have q40 := (Plot.app (@legal_ieval_const q35.obj q11.obj q36 q35) (plot_id q35) :); have q41 := (Plot.app (Plot.app
                                                                      (@Sector.legal_obj G κ C q35) q39) (Plot.app (Plot.asLegal q14 q35) q40) :); have q42 := (Plot.app (Plot.app (@Sector.legal_see G κ C q35) q39) (Plot.app
                                                                      (Plot.asLegal q14 q35) q40) :); have q43 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q35) q40 :); have q44 := (Plot.app
                                                                      (@legal_ieval_const q7.obj q2.obj q8 q35) q43 :); have q47 := (fun (q45 : NSA.Obj.El q35.obj) => @HFinset.instSingletonEl._proof_1 A (q9 (ieval q12 (ieval q36 q45))) :);
                                                                      have q49 := (@legal_auto _ _ _ q48 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) q35 :);
                                                                      have q50 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q49 (Plot.app (Plot.asLegal q10 q35) q43) :); have q51 := (Plot.app (Plot.app (Plot.asLegal q5 q35) q44)
                                                                      (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q50) :); have q52 := (Plot.app (Plot.app (@legal_e G κ C q35) q41) (Plot.app q42 (Plot.app q51 q38)) :);
                                                                      have q54 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) q53 q35 :); have q55 := (Plot.app (Plot.app (Plot.asLegal q5 q35) q44) q54 :); (Plot.app q52 (Plot.app q42
                                                                      (Plot.app q55 q38)) :) :); have q58 := (@plot_fun q11 (fun i => NSA.Obj.El (Sea A)) (fun i x => Scale.R G) q6 q57 (fun i => instLawElInternalSpaceDyn (Sea A)) (fun i x =>
                                                                      Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => e (Sector.see (q13 i) (q4 (ieval q8 (ieval q12 i)) {q9 (ieval q12 i)} x)) (Sector.see (q13 i) (q4 (ieval q8
                                                                      (ieval q12 i)) q53 x))) q56 :); (Plot.app q34 q58 :) :); (@plot_fun q7 (fun i => Sector V) (fun i x => Scale.R G) (Space.prod C.zoneSpace C.zoneSpace) q57 (fun i =>
                                                                      Sector.instLawProdZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => ravg fun x => e (Sector.see t (q4 (ieval q8 i) {q9 i} x)) (Sector.see t (q4
                                                                      (ieval q8 i) q53 x))) q59 :) :); (@plot_fun q2 (fun i => NSA.Obj.El A) (fun i x => Sector V → Scale.R G) q6 q64 (fun i => instLawElInternalSpaceDyn A) (fun i x =>
                                                                      instLawForallHom) (fun i i_1 t => ravg fun x => e (Sector.see t (q4 i {i_1} x)) (Sector.see t (q4 i q53 x))) q63 :) :);
                                                                      (@plot_fun q1 (fun i => Board A V) (fun i x => NSA.Obj.El A → Sector V → Scale.R G) (Space.hom q6 (Space.hom q6 (Flag.space C))) (Space.hom q6 q64) (fun i =>
                                                                         instLawForallHom) (fun i x => instLawForallHom) (fun i X i_1 t => ravg fun x => e (Sector.see t (X {i_1} x)) (Sector.see t (X q53 x))) q66 :))
theorem legal_rock : Legal (rock (V:=V) (A:=A)) := by unfold rock; (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1
                                                                    let q6 := internalSpace Dyn
                                                                    let q7 := HFinset A
                                                                    have q30 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                                                                    have q31 := @Scale.instSmallProdObj _ _ _ q30 instSmallRootSheet
                                                                    have q32 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                                                                    have q33 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q32)
                                                                    have q34 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q31 q33)
                                                                    have q38 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                                                                    have q39 := @instHFiniteProdObj _ _ q38 (instHFiniteHFin extent)
                                                                    have q40 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                                                                    have q41 := @instHFiniteOfTestable _ (@instTestableOfAir _ q40)
                                                                    have q42 := @instHFiniteArr _ _ q41 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                                    let q68 := Space.witness q6
                                                                    have q71 := @instHFiniteArr _ _ q39 q42
                                                                    have q72 := @tape_nonempty A Reed
                                                                    let q75 := Space.hom (Space.prod C.zoneSpace C.zoneSpace) q68
                                                                    let q78 := Space.hom q6 q75
                                                                    let q81 := Space.hom q6 q78
                                                                    let q84 := Space.hom q6 q81
                                                                    exact fun (q1 : Probe) => have q86 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Board A V) (q5 : Plot q4) => have q83 := (fun
                                                                      (q8 : Probe) (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → NSA.Obj.El q7) (q11 : Plot q10) => have q80 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                      (Arr q12.obj q8.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El q7) (q15 : Plot q14) => have q77 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj))
                                                                      (q18 : NSA.Obj.El q16.obj → NSA.Obj.El q7) (q19 : Plot q18) => have q74 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q16.obj))
                                                                      (q22 : NSA.Obj.El q20.obj → NSA.Obj.El q7) (q23 : Plot q22) => have q70 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q20.obj))
                                                                      (q26 : NSA.Obj.El q24.obj → Sector V) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Sea A) q24 :);
                                                                      have q35 := (plot_proof (fun (q29 : NSA.Obj.El q24.obj) => q34) :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q24) q28) (fun
                                                                      (q29 : NSA.Obj.El q24.obj) => q34) q35 :); have q43 := (fun (q37 : NSA.Obj.El q24.obj) => @instHFiniteArr _ _ q39 q42 :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ q36 q43
                                                                      (plot_proof q43) :); have q46 := (fun (q45 : NSA.Obj.El q24.obj) => @tape_nonempty A Reed :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q44 q46 (plot_proof q46) :);
                                                                      have q67 := (fun (q48 : Probe) (q49 : NSA.Obj.El (Arr q48.obj q24.obj)) (q50 : NSA.Obj.El q48.obj → NSA.Obj.El (Sea A)) (q51 : Plot q50) => have q52 := (@legal_auto _ _ _
                                                                      (@Obj.instAllLegal G κ C) V q48 :); have q53 := (Plot.app (@legal_ieval_const q48.obj q24.obj q49 q48) (plot_id q48) :); have q54 := (Plot.app (Plot.app
                                                                      (@Sector.legal_obj G κ C q48) q52) (Plot.app (Plot.asLegal q27 q48) q53) :); have q55 := (Plot.app (Plot.app (@Sector.legal_see G κ C q48) q52) (Plot.app
                                                                      (Plot.asLegal q27 q48) q53) :); have q56 := (Plot.app (@legal_ieval_const q24.obj q20.obj q25 q48) q53 :); have q57 := (Plot.app
                                                                      (@legal_ieval_const q20.obj q16.obj q21 q48) q56 :); have q58 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q48) q57 :); have q59 := (Plot.app
                                                                      (@legal_ieval_const q12.obj q8.obj q13 q48) q58 :); have q60 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q48) q59 :); have q61 := (Plot.app (Plot.app
                                                                      (Plot.asLegal q5 q48) q60) (Plot.app (Plot.asLegal q11 q48) q59) :); have q62 := (Plot.app (Plot.app (@Flag.legal_quadGap G κ C q48) q54) (Plot.app q55
                                                                      (Plot.app q61 q51)) :); have q63 := (Plot.app (Plot.app (Plot.asLegal q5 q48) q60) (Plot.app (Plot.asLegal q15 q48) q58) :); have q64 := (Plot.app (Plot.app
                                                                      (Plot.asLegal q5 q48) q60) (Plot.app (Plot.asLegal q19 q48) q57) :); have q65 := (Plot.app (Plot.app q62 (Plot.app q55 (Plot.app q63 q51))) (Plot.app q55
                                                                      (Plot.app q64 q51)) :); have q66 := (Plot.app (Plot.app (Plot.asLegal q5 q48) q60) (Plot.app (Plot.asLegal q23 q48) q56) :); (Plot.app q65 (Plot.app q55
                                                                      (Plot.app q66 q51)) :) :); have q69 := (@plot_fun q24 (fun i => NSA.Obj.El (Sea A)) (fun i x => Scale.R G) q6 q68 (fun i => instLawElInternalSpaceDyn (Sea A)) (fun i x =>
                                                                      Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => Flag.quadGap (Sector.see (q26 i) (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))) (q10 (ieval q13
                                                                      (ieval q17 (ieval q21 (ieval q25 i))))) x)) (Sector.see (q26 i) (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))) (q14 (ieval q17 (ieval q21
                                                                      (ieval q25 i)))) x)) (Sector.see (q26 i) (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))) (q18 (ieval q21 (ieval q25 i))) x)) (Sector.see (q26 i) (q4
                                                                      (ieval q9 (ieval q13 (ieval q17 (ieval q21 (ieval q25 i))))) (q22 (ieval q25 i)) x))) q67 :); (Plot.app q47 q69 :) :); (@plot_fun q20 (fun i => Sector V) (fun i x =>
                                                                      Scale.R G) (Space.prod C.zoneSpace C.zoneSpace) q68 (fun i => Sector.instLawProdZoneSpace) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i t => ravg fun x =>
                                                                      Flag.quadGap (Sector.see t (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 i)))) (q10 (ieval q13 (ieval q17 (ieval q21 i)))) x)) (Sector.see t (q4 (ieval q9 (ieval q13
                                                                      (ieval q17 (ieval q21 i)))) (q14 (ieval q17 (ieval q21 i))) x)) (Sector.see t (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 i)))) (q18 (ieval q21 i)) x)) (Sector.see t
                                                                      (q4 (ieval q9 (ieval q13 (ieval q17 (ieval q21 i)))) (q22 i) x))) q70 :) :); (@plot_fun q16 (fun i => NSA.Obj.El q7) (fun i x => Sector V → Scale.R G) q6 q75 (fun i =>
                                                                      instLawElInternalSpaceDyn q7) (fun i x => instLawForallHom) (fun i d t => ravg fun x => Flag.quadGap (Sector.see t (q4 (ieval q9 (ieval q13 (ieval q17 i))) (q10
                                                                      (ieval q13 (ieval q17 i))) x)) (Sector.see t (q4 (ieval q9 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i)) x)) (Sector.see t (q4 (ieval q9 (ieval q13 (ieval q17 i)))
                                                                      (q18 i) x)) (Sector.see t (q4 (ieval q9 (ieval q13 (ieval q17 i))) d x))) q74 :) :); (@plot_fun q12 (fun i => NSA.Obj.El q7) (fun i x =>
                                                                      NSA.Obj.El q7 → Sector V → Scale.R G) q6 q78 (fun i => instLawElInternalSpaceDyn q7) (fun i x => instLawForallHom) (fun i c d t => ravg fun x => Flag.quadGap
                                                                      (Sector.see t (q4 (ieval q9 (ieval q13 i)) (q10 (ieval q13 i)) x)) (Sector.see t (q4 (ieval q9 (ieval q13 i)) (q14 i) x)) (Sector.see t (q4 (ieval q9 (ieval q13 i)) c x))
                                                                      (Sector.see t (q4 (ieval q9 (ieval q13 i)) d x))) q77 :) :); (@plot_fun q8 (fun i => NSA.Obj.El q7) (fun i x =>
                                                                      NSA.Obj.El q7 → NSA.Obj.El q7 → Sector V → Scale.R G) q6 q81 (fun i => instLawElInternalSpaceDyn q7) (fun i x => instLawForallHom) (fun i b c d t => ravg fun x =>
                                                                      Flag.quadGap (Sector.see t (q4 (ieval q9 i) (q10 i) x)) (Sector.see t (q4 (ieval q9 i) b x)) (Sector.see t (q4 (ieval q9 i) c x)) (Sector.see t (q4
                                                                      (ieval q9 i) d x))) q80 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q7) (fun i x => NSA.Obj.El q7 → NSA.Obj.El q7 → NSA.Obj.El q7 → Sector V → Scale.R G) q6 q84 (fun i =>
                                                                      instLawElInternalSpaceDyn q7) (fun i x => instLawForallHom) (fun i a b c d t => ravg fun x => Flag.quadGap (Sector.see t (q4 i a x)) (Sector.see t (q4 i b x))
                                                                      (Sector.see t (q4 i c x)) (Sector.see t (q4 i d x))) q83 :) :);
                                                                      (@plot_fun q1 (fun i => Board A V) (fun i x => NSA.Obj.El q7 → NSA.Obj.El q7 → NSA.Obj.El q7 → NSA.Obj.El q7 → Sector V → Scale.R G) (Space.hom q6 (Space.hom q6
                                                                         (Flag.space C))) (Space.hom q6 q84) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i X a b c d t => ravg fun x => Flag.quadGap (Sector.see t (X a x))
                                                                         (Sector.see t (X b x)) (Sector.see t (X c x)) (Sector.see t (X d x))) q86 :))

theorem rock_nn (a b c d t) (lx : Legal X) : 0 ≤ rock X a b c d t := by
  unfold rock; (suffices q0 : ∀ (i : NSA.Obj.El (Sea A)), 0 ≤ Flag.quadGap (Sector.see t (X a i)) (Sector.see t (X b i)) (Sector.see t (X c i)) (Sector.see t (X d i)) from (by
                   set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   have q1 := @Scale.instSmallProdObj _ _ _ instSmallRootPiece instSmallRootDepth
                   have q2 := @Scale.instSmallProdObj _ _ _ q1 instSmallRootSheet
                   have q3 := @Scale.instSmallFixedOfFinite root _ Bool.instFinite
                   have q4 := @instAirArrOfSmallRoot _ _ (@instSmallRootOfLocTier _ qi1) (@instAirOfSmallRoot _ q3)
                   have q5 := @instTestableOfAir _ (@instAirArrOfSmallRoot _ _ q2 q4)
                   have q6 := @instHFiniteProdObj _ _ (instHFiniteHFin chunks) (instHFiniteHFin height)
                   have q7 := @instHFiniteProdObj _ _ q6 (instHFiniteHFin extent)
                   have q8 := @instAirOfSmallRoot _ (@instSmallRootOfLocTier _ qi1)
                   have q9 := @instHFiniteOfTestable _ (@instTestableOfAir _ q8)
                   have q10 := @instHFiniteArr _ _ q9 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                   have q11 := @instHFiniteArr _ _ q7 q10
                   have q12 := @tape_nonempty A Reed
                   let q13 := HDist.measure (HDist.unif (Sea A))
                   have q14 := @instDisplayRElRexpectOfNat _ G _ (@HMeasure.slim_of_testable _ q13 q5)
                   have q31 := fun (q15 : Probe) (q16 : NSA.Obj.El q15.obj → NSA.Obj.El (Sea A)) (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) (Sector.obj t) q15 :); have q19 := (@legal_auto _ _ _
                     (@Obj.instAllLegal G κ C) V q15 :); have q20 := (@legal_auto _ _ _ (@Sector.instAllLegal G κ C V) t q15 :); have q21 := (Plot.app (Plot.app (@Sector.legal_see G κ C q15) q19) q20 :); have q22 := (@legal_auto _ _ _
                     (NSA.instAllLegalEl (HFinset A)) a q15 :); have q23 := (Plot.app q21 (Plot.app (Plot.app (lx q15) q22) q17) :); have q24 := (Plot.app (Plot.app (@Flag.legal_quadGap G κ C q15) q18) q23 :); have q25 := (@legal_auto _ _ _
                     (NSA.instAllLegalEl (HFinset A)) b q15 :); have q26 := (Plot.app q21 (Plot.app (Plot.app (lx q15) q25) q17) :); have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) c q15 :); have q28 := (Plot.app q21
                     (Plot.app (Plot.app (lx q15) q27) q17) :); have q29 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset A)) d q15 :); have q30 := (Plot.app q21 (Plot.app (Plot.app (lx q15) q29) q17) :);
                     (Plot.app (Plot.app (Plot.app q24 q26) q28) q30 :)
                   have q32 := @legal_fun (NSA.Obj.El (Sea A)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Sea A)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
                     Flag.quadGap (Sector.see t (X a i)) (Sector.see t (X b i)) (Sector.see t (X c i)) (Sector.see t (X d i))) q31
                   have q33 := @HMeasure.slim_of_testable _ q13 q5
                   have q34 := @instModMassMeasure (Sea A) G (HDist.unif (Sea A))
                   have q35 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Sea A)) ravg (instSummatorRElReval q13) (fun i => Flag.quadGap (Sector.see t (X a i)) (Sector.see t (X b i)) (Sector.see t (X c i)) (Sector.see t
                     (X d i))) q32
                   have q36 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q33 q34 _ (@instSupportSupp (Sea A) q13)
                   have q37 := @Scale.instIsStrictOrderedRingR G
                   exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (@Display.probability _ _ _ _ _ _ q14 0 rfl) q35 True.intro q0)); intro; exact Flag.quadGap_nonneg ..

def Away (s a b c d : HFinset A) :=
  Rect a b c d ∧ Off s a ∧ Off s b ∧ Off s c ∧ Off s d

/-- Sector observations with mean length localized at m;
mean singleton displacement and gap comparisons for induced flags.
Ask for flatness only away from pivot columns. -/
structure Roll (X : Board A V) (m : G.R) (s : HFinset A) (i : A)
    {J : NSA.Obj.{0}} [Testable J] [Nonempty J] (t : J → V.Sector) : Prop where
  legal : Legal t
  tight : ∀ j, Tight (t j)
  weight : Mild pebble m (ravg fun j => wt (t j))
  heavy : ¬ Small pebble m (ravg fun j => wt (t j))
  signal : ¬ Small pebble m (ravg fun j => tick X i (t j))
  flat : ∀ a b c d, Away s a b c d → Small beach m (ravg fun j => rock X a b c d (t j))
