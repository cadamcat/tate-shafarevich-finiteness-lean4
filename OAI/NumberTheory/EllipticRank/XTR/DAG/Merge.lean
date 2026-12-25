-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.List

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {m n : ℤˢ} (mx : FitsZ G m)

/-- Merge x (through j levels) with y. -/
def weave (x y : ℤˢ → V.Sector) (j k : ℤˢ) : V.Sector :=
  letI := (mx.mono v.fine).seg
  Sector.join fun i : ZSeg 0 m =>
    x (min (ZSeg.val i) j) ⊓ y (k - min (ZSeg.val i) j)

abbrev merge (x y : ℤˢ → V.Sector) := v.weave mx x y m

set_option maxRecDepth 100000 in
theorem legal_weave : Legal (@weave G H D κ C κ₂ E V O v) := by unfold weave; (set_option backward.isDefEq.respectTransparency false in
                                                                                        let q6 := internalSpace Dyn
                                                                                        let q15 := Space.prod E.zoneSpace E.zoneSpace
                                                                                        let q16 := Space.hom q6 q15
                                                                                        have q30 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
                                                                                        have q82 := fun {q79 : NSA.Obj.El (fixed ℤ)} (q80 : FitsZ G q79) => FitsZ.seg (FitsZ.mono q80 (@fine G H κ C κ₂ E D V O v))
                                                                                        let q87 := Space.hom q6 q16
                                                                                        let q90 := Space.hom q16 q87
                                                                                        let q93 := Space.hom q16 q90
                                                                                        exact fun (q1 : Probe) => have q95 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℤ))
                                                                                          (q5 : Plot q4) => have q92 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : ∀ (j : NSA.Obj.El q7.obj), FitsZ G (q4 (ieval q8 j)))
                                                                                          (q10 : Plot q9) => have q89 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℤ) → Sector V)
                                                                                          (q14 : Plot q13) => have q86 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q11.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El
                                                                                          (fixed ℤ) → Sector V) (q20 : Plot q19) => have q84 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q17.obj))
                                                                                          (q23 : NSA.Obj.El q21.obj → NSA.Obj.El (fixed ℤ)) (q24 : Plot q23) => have q78 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q21.obj))
                                                                                          (q27 : NSA.Obj.El q25.obj → NSA.Obj.El (fixed ℤ)) (q28 : Plot q27) => have q29 := (@legal_auto _ _ _ (@Obj.instAllLegal H κ₂ E) V q25 :);
                                                                                          have q31 := (@legal_auto _ _ _ q30 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) q25 :); have q32 := (Plot.app
                                                                                          (@legal_ieval_const q25.obj q21.obj q26 q25) (plot_id q25) :); have q33 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q25) q32 :);
                                                                                          have q34 := (Plot.app (@legal_ieval_const q17.obj q11.obj q18 q25) q33 :); have q35 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q25) q34 :);
                                                                                          have q36 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q25) q35 :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q31 (Plot.app
                                                                                          (Plot.asLegal q5 q25) q36) :); have q38 := (Transfer.Prog.plot_readType _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q37 :);
                                                                                          have q39 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Sector.legal_join H κ₂ E q25) q29) (fun i => ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q18 (ieval q22
                                                                                          (ieval q26 i))))))) q38 :); have q43 := (fun (q40 : NSA.Obj.El q25.obj) => have q41 := (q9 (ieval q12 (ieval q18 (ieval q22 (ieval q26 q40)))) :);
                                                                                          (FitsZ.seg (FitsZ.mono q41 (@fine G H κ C κ₂ E D V O v)) :) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ q39 q43 (@plot_proof q25 _ q43) :);
                                                                                          have q76 := (fun (q45 : Probe) (q46 : NSA.Obj.El (Arr q45.obj q25.obj)) (q47 : (j : NSA.Obj.El q45.obj) → NSA.Obj.El (ZSeg 0 (q4 (ieval q8 (ieval q12
                                                                                          (ieval q18 (ieval q22 (ieval q26 (ieval q46 j))))))))) (q48 : Plot q47) => have q49 := (@legal_auto _ _ _ (@Obj.instAllLegal H κ₂ E) V q45 :);
                                                                                          have q50 := (Plot.app (@legal_ieval_const q45.obj q25.obj q46 q45) (plot_id q45) :); have q51 := (Plot.app
                                                                                          (@legal_ieval_const q25.obj q21.obj q26 q45) q50 :); have q52 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q45) q51 :); have q53 := (Plot.app
                                                                                          (@legal_ieval_const q17.obj q11.obj q18 q45) q52 :); have q56 := (fun (q54 : NSA.Obj.El q45.obj) => @instMinHy._proof_1 ℤ Int.instMin (ZSeg.val
                                                                                          (q47 q54)) (q23 (ieval q26 (ieval q46 q54))) :); have q57 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q45 :);
                                                                                          have q60 := (fun (q58 : NSA.Obj.El q45.obj) => @ZSeg.val._proof_1 0 (q4 (ieval q8 (ieval q12 (ieval q18 (ieval q22 (ieval q26 (ieval q46 q58)))))))
                                                                                          (q47 q58) :); have q61 := (@legal_auto _ _ _ q30 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) q45 :);
                                                                                          have q62 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q45) q53 :); have q63 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q45) q62 :);
                                                                                          have q64 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q61 (Plot.app (Plot.asLegal q5 q45) q63) :); have q65 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                          ↥(Finset.Icc ρ.1.2 ρ.2)) q64 q48 :); have q66 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℤ) _ _ (fun i => ZSeg.val (q47 i)) q57
                                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q65) :); have q67 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q66 (Plot.app (Plot.asLegal q24 q45) q51) :);
                                                                                          have q68 := (Plot.app (Plot.app (Plot.asLegal q14 q45) q53) (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q67) :); have q69 := (Plot.app (Plot.app
                                                                                          (@Sector.legal_inf H κ₂ E q45) q49) q68 :); have q72 := (fun (q70 : NSA.Obj.El q45.obj) => @instSubHy._proof_1 ℤ Int.instSub (q27 (ieval q46 q70))
                                                                                          (min (ZSeg.val (q47 q70)) (q23 (ieval q26 (ieval q46 q70)))) :); have q73 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q57 (Plot.app
                                                                                          (Plot.asLegal q28 q45) q50) :); have q74 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q73 (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q67) :);
                                                                                          have q75 := (Plot.app (Plot.app (Plot.asLegal q20 q45) q52) (@Transfer.Prog.plot_read _ _ _ _ _ _ q72 q74) :); (Plot.app q69 q75 :) :);
                                                                                          have q77 := (@plot_fun q25 (fun i => NSA.Obj.El (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q18 (ieval q22 (ieval q26 i)))))))) (fun i x =>
                                                                                          Sector V) q6 q15 (fun i => instLawElInternalSpaceDyn (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q18 (ieval q22 (ieval q26 i)))))))) (fun i x =>
                                                                                          Sector.instLawProdZoneSpace) (fun i i_1 => q13 (ieval q18 (ieval q22 (ieval q26 i))) (min (ZSeg.val i_1) (q23 (ieval q26 i))) ⊓ q19 (ieval q22
                                                                                          (ieval q26 i)) (q27 i - min (ZSeg.val i_1) (q23 (ieval q26 i)))) q76 :); (Plot.app q44 q77 :) :); (@plot_fun q21 (fun i => NSA.Obj.El (fixed ℤ))
                                                                                          (fun i x => Sector V) q6 q15 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sector.instLawProdZoneSpace) (fun (i : NSA.Obj.El q21.obj) =>
                                                                                          fun (k : NSA.Obj.El (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q18 (ieval q22 i)))))) (q82 (q9 (ieval q12 (ieval q18
                                                                                          (ieval q22 i))))) (fun i_1 => q13 (ieval q18 (ieval q22 i)) (min (ZSeg.val i_1) (q23 i)) ⊓ q19 (ieval q22 i) (k - min (ZSeg.val i_1)
                                                                                          (q23 i)))) q78 :) :); (@plot_fun q17 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => NSA.Obj.El (fixed ℤ) → Sector V) q6 q16 (fun i =>
                                                                                          instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q17.obj) => fun (j : NSA.Obj.El (fixed ℤ)) => fun
                                                                                          (k : NSA.Obj.El (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q18 i))))) (q82 (q9 (ieval q12 (ieval q18 i))))
                                                                                          (fun i_1 => q13 (ieval q18 i) (min (ZSeg.val i_1) j) ⊓ q19 i (k - min (ZSeg.val i_1) j))) q84 :) :); (@plot_fun q11 (fun i => NSA.Obj.El
                                                                                          (fixed ℤ) → Sector V) (fun i x => NSA.Obj.El (fixed ℤ) → NSA.Obj.El (fixed ℤ) → Sector V) q16 q87 (fun i => instLawForallHom) (fun i x =>
                                                                                          instLawForallHom) (fun (i : NSA.Obj.El q11.obj) => fun (y : NSA.Obj.El (fixed ℤ) → Sector V) => fun (j : NSA.Obj.El (fixed ℤ)) => fun (k : NSA.Obj.El
                                                                                          (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 (q4 (ieval q8 (ieval q12 i)))) (q82 (q9 (ieval q12 i))) (fun i_1 => q13 i (min (ZSeg.val i_1) j) ⊓ y
                                                                                          (k - min (ZSeg.val i_1) j))) q86 :) :); (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℤ) → Sector V) (fun i x => (NSA.Obj.El
                                                                                          (fixed ℤ) → Sector V) → NSA.Obj.El (fixed ℤ) → NSA.Obj.El (fixed ℤ) → Sector V) q16 q90 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun
                                                                                          (i : NSA.Obj.El q7.obj) => fun (x : NSA.Obj.El (fixed ℤ) → Sector V) => fun (y : NSA.Obj.El (fixed ℤ) → Sector V) => fun (j : NSA.Obj.El (fixed ℤ)) =>
                                                                                          fun (k : NSA.Obj.El (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 (q4 (ieval q8 i))) (q82 (q9 i)) (fun i_1 => x (min (ZSeg.val i_1) j) ⊓ y (k - min
                                                                                          (ZSeg.val i_1) j))) q89 :) :); (@plot_fun q2 (fun i => FitsZ G (q4 i)) (fun i x => (NSA.Obj.El (fixed ℤ) → Sector V) → (NSA.Obj.El
                                                                                          (fixed ℤ) → Sector V) → NSA.Obj.El (fixed ℤ) → NSA.Obj.El (fixed ℤ) → Sector V) (trivialSpace Unit) q93 (fun i => instLawTrivialSpaceUnit (FitsZ G
                                                                                          (q4 i))) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun (mx : FitsZ G (q4 i)) => fun (x : NSA.Obj.El (fixed ℤ) → Sector V) => fun
                                                                                          (y : NSA.Obj.El (fixed ℤ) → Sector V) => fun (j : NSA.Obj.El (fixed ℤ)) => fun (k : NSA.Obj.El (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 (q4 i))
                                                                                          (q82 mx) (fun i_1 => x (min (ZSeg.val i_1) j) ⊓ y (k - min (ZSeg.val i_1) j))) q92 :) :);
                                                                                          (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => FitsZ G x → (NSA.Obj.El (fixed ℤ) → Sector V) → (NSA.Obj.El
                                                                                             (fixed ℤ) → Sector V) → NSA.Obj.El (fixed ℤ) → NSA.Obj.El (fixed ℤ) → Sector V) q6 (Space.hom (trivialSpace Unit) q93) (fun i =>
                                                                                             instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun {m : NSA.Obj.El (fixed ℤ)} => fun
                                                                                             (mx : FitsZ G m) => fun (x : NSA.Obj.El (fixed ℤ) → Sector V) => fun (y : NSA.Obj.El (fixed ℤ) → Sector V) => fun (j : NSA.Obj.El (fixed ℤ)) => fun
                                                                                             (k : NSA.Obj.El (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 m) (q82 mx) (fun i => x (min (ZSeg.val i) j) ⊓ y (k - min (ZSeg.val i) j))) q95 :))
theorem legal_merge : Legal (@merge G H D κ C κ₂ E V O v) := by unfold merge; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app
                                                                  (Plot.app (Plot.app (legal_weave v J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                                  (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (plot_proof fun i => x_1 (ieval r_1 (ieval r_2 i)))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                                                  (plot_id J_3)))) a_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))))

variable {v} {x y : ℤˢ → V.Sector}
variable (hx : v.Ready m x) (hy : v.Ready n y)
variable {j : ℤˢ} (j0 : 0 ≤ j) (jm : j ≤ m)
include hx hy j0 jm

theorem weave_le {k} {w} :
    v.weave mx x y j k ≤ w ↔ ∀ i, 0 ≤ i → i ≤ j → x i ⊓ y (k-i) ≤ w := by
  have lx : Legal x := hx.leg; have ly := hy.leg
  have := (mx.mono v.fine).seg
  unfold weave; rw [Sector.join_le_iff (lx := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto V J)) (Plot.app (lx J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)
                                                   (fun ρ => ℤ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J)
                                                   (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ =>
                                                   ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) m) J) a)))
                                                   (legal_auto j J))))) (Plot.app (ly J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ =>
    ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty k) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ)
    (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
    (fixed ℤ) Transfer.Prog.empty 0) m) J) a))) (legal_auto j J)))))))]
  constructor
  · intro h i lo hi
    simpa [min_eq_left hi] using h (ZSeg.mk i lo (hi.trans jm))
  · intro h i
    exact h _ (le_min (ZSeg.lo i) j0) (min_le_right ..)

theorem le_weave (k i) (l : 0 ≤ i) (h : i ≤ j) : x i ⊓ y (k-i) ≤ v.weave mx x y j k :=
  (weave_le mx hx hy j0 jm).mp le_rfl _ l h

theorem weave_lower (k) : y k ≤ v.weave mx x y j k := by
  simpa [hx.below le_rfl,inf_eq_right.mpr (hy.upper k)]
    using le_weave mx hx hy j0 jm k 0 le_rfl j0

theorem weave_upper (k) : v.weave mx x y j k ≤ y (k-j) :=
  (weave_le mx hx hy j0 jm).mpr fun _ _ h => inf_le_right.trans (hy.anti (by linarith))

theorem ready_weave : v.Ready (j+n) (v.weave mx x y j) where
  leg := by have lx : Legal x := hx.leg; have ly : Legal y := hy.leg; exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_weave v I) (legal_auto m I)) (plot_proof fun i => mx)) (lx I)) (ly I)) (legal_auto j I)
  anti k l e := (weave_le mx hx hy j0 jm).mpr fun i a b =>
    (inf_le_inf le_rfl (hy.anti (sub_le_sub_right e i))).trans
      (le_weave mx hx hy j0 jm k i a b)
  below h := le_antisymm ((weave_upper mx hx hy j0 jm _).trans (hy.upper _))
    ((hy.below h).symm.trans_le (weave_lower mx hx hy j0 jm _))
  above h := le_antisymm
    ((weave_upper mx hx hy j0 jm _).trans_eq (hy.above (by linarith)))
    ((hy.lower _).trans (weave_lower mx hx hy j0 jm _))

omit j0 jm in
theorem ready_merge : v.Ready (m+n) (v.merge mx x y) :=
  ready_weave mx hx hy mx.nn le_rfl

omit j0 jm in
theorem weave_zero : v.weave mx x y 0 = y := by
  funext k
  exact le_antisymm (by simpa using weave_upper mx hx hy le_rfl mx.nn k)
    (weave_lower mx hx hy le_rfl mx.nn k)

omit jm in
theorem weave_step (s : j+1 ≤ m) (k) :
    let w := v.weave mx x y
    let c := fun t => x (j+1) ⊓ y (t-(j+1))
    w j k ⊔ c k = w (j+1) k ∧ w j k ⊓ c k = c (k+1) := by
  dsimp
  have b : j ≤ j+1 := by linarith
  have t := j0.trans b
  have a := b.trans s
  constructor
  · apply le_antisymm
    · exact sup_le ((weave_le mx hx hy j0 a).mpr fun i l h =>
        le_weave mx hx hy t s k i l (h.trans b))
        (le_weave mx hx hy t s k _ t le_rfl)
    · refine (weave_le mx hx hy t s).mpr fun i l h => ?_
      rcases lt_or_eq_of_le h with g|rfl
      · exact (le_weave mx hx hy j0 a k i l (by (suffices q0 : ∀ (x29 : ℤ), ∀ {x30 : ℤ}, (@LT.lt ℤ ConditionallyCompleteLattice.toConditionallyCompletePartialOrder.toLT x29 (@HAdd.hAdd ℤ ℤ ℤ _ x30 (@OfNat.ofNat ℤ
                                                   (nat_lit 1) One.toOfNat1))) → x29 ≤ x30 from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ i _ q2
                                                      (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 j q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ q4
                                                      (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 1 _ (fun i => 1) q7 (@Transfer.tr_std q1 ℤ 1) :);
                                                      have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd j 1) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (j + 1) _ (fun i =>
                                                      q4 i + 1) q6 q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q10 :); have q19 := (fun (q12 : Reidx q1) (q13 : ∀ (i : ShelfModel.Sample), q2 (q12.run i) < q4
                                                      (q12.run i) + 1) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ i _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :);
                                                      have q15 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ j _ (fun i => q4 (q12.run i)) q14 (Rep.reidx q5 q12) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                      ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 _ (q13 q17)) :); (Transfer.doneBase q12.stage _ q18 :) :);
                                                      (Transfer.dischargeProof _ _ _ g _ q11 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q20 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q22 :)
                                                    exact Transfer.doneClose _ _ q24); clear j j0 weave_step s b t a i l h g; intro i j g); omega)).trans le_sup_left
      · exact le_sup_right
  · rw [show k+1-(j+1) = k-j by ring]
    exact le_antisymm (le_inf (inf_le_right.trans inf_le_left)
      (inf_le_left.trans (weave_upper mx hx hy j0 a k)))
      (le_inf ((inf_le_inf (hx.anti b) le_rfl).trans
        (le_weave mx hx hy j0 a k j j0 le_rfl))
        (inf_le_inf le_rfl (hy.anti (by linarith))))

end OAI.NumberTheory.RankCircuits.XTR.Vertical
