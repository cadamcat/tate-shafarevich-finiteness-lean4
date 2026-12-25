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

variable {N : ℤˢ} (cap : FitsZ G N)

def gate (n i j : ℤˢ) (a : V.Sector) :=
  if i ≤ 0 then v.north else
    if i ≤ j ∧ j ≤ n then a ⊓ v.north ⊔ v.south else v.south

def form (n : ℤˢ) (z : ZSeg 0 N → V.Sector) (i : ℤˢ) :=
  letI := (cap.mono v.fine).seg
  Sector.join fun j => v.gate n i (ZSeg.val j) (z j)

theorem legal_gate : Legal v.gate := by unfold gate; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_ite (Transfer.Prog.plot_readProp
                                          ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
                                          (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (legal_auto 0 J_3)))
                                          (legal_auto v.north J_3) (plot_ite (Plot.app (Plot.app (legal_and J_3) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ)
  (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.asLegal a J_3) (Plot.app
  (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))) (Plot.app (Plot.app (Plot.app (Sector.legal_sup J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app
  (Sector.legal_inf J_3) (legal_auto V J_3)) a_3) (legal_auto v.north J_3))) (legal_auto v.south J_3)) (legal_auto v.south J_3))
set_option maxRecDepth 100000 in
theorem legal_form : Legal (@form G H D κ C κ₂ E V O v) := by unfold form; (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q6 := internalSpace Dyn
                                                                                     let q19 := Space.prod E.zoneSpace E.zoneSpace
                                                                                     let q20 := Space.hom q6 q19
                                                                                     have q26 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℤ)))
                                                                                     have q64 := fun {q61 : NSA.Obj.El (fixed ℤ)} (q62 : FitsZ G q61) => FitsZ.seg (FitsZ.mono q62 (@fine G H κ C κ₂ E D V O v))
                                                                                     let q69 := Space.hom q20 q20
                                                                                     let q72 := Space.hom q6 q69
                                                                                     exact fun (q1 : Probe) => have q74 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℤ))
                                                                                       (q5 : Plot q4) => have q71 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : ∀ (j : NSA.Obj.El q7.obj), FitsZ G (q4 (ieval q8 j)))
                                                                                       (q10 : Plot q9) => have q68 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El (fixed ℤ))
                                                                                       (q14 : Plot q13) => have q66 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : (j : NSA.Obj.El q15.obj) → NSA.Obj.El (ZSeg 0 (q4
                                                                                       (ieval q8 (ieval q12 (ieval q16 j))))) → Sector V) (q18 : Plot q17) => have q60 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q15.obj))
                                                                                       (q23 : NSA.Obj.El q21.obj → NSA.Obj.El (fixed ℤ)) (q24 : Plot q23) => have q25 := (@legal_auto _ _ _ (@Obj.instAllLegal H κ₂ E) V q21 :);
                                                                                       have q27 := (@legal_auto _ _ _ q26 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) q21 :); have q28 := (Plot.app
                                                                                       (@legal_ieval_const q21.obj q15.obj q22 q21) (plot_id q21) :); have q29 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q21) q28 :);
                                                                                       have q30 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q21) q29 :); have q31 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q21) q30 :);
                                                                                       have q32 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q27 (Plot.app (Plot.asLegal q5 q21) q31) :); have q33 := (Transfer.Prog.plot_readType _ (fun ρ =>
                                                                                       ↥(Finset.Icc ρ.1.2 ρ.2)) q32 :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Sector.legal_join H κ₂ E q21) q25) (fun i => ZSeg 0 (q4 (ieval q8
                                                                                       (ieval q12 (ieval q16 (ieval q22 i)))))) q33 :); have q37 := (fun (q35 : NSA.Obj.El q21.obj) => have q36 := (FitsZ.mono (q9 (ieval q12 (ieval q16
                                                                                       (ieval q22 q35)))) (@fine G H κ C κ₂ E D V O v) :); (FitsZ.seg q36 :) :); have q38 := (@Plot.app _ _ _ _ _ _ _ _ q34 q37 (@plot_proof q21 _ q37) :);
                                                                                       have q58 := (fun (q39 : Probe) (q40 : NSA.Obj.El (Arr q39.obj q21.obj)) (q41 : (j : NSA.Obj.El q39.obj) → NSA.Obj.El (ZSeg 0 (q4 (ieval q8 (ieval q12
                                                                                       (ieval q16 (ieval q22 (ieval q40 j)))))))) (q42 : Plot q41) => have q43 := (Plot.app (@legal_ieval_const q39.obj q21.obj q40 q39) (plot_id q39) :);
                                                                                       have q44 := (Plot.app (@legal_ieval_const q21.obj q15.obj q22 q39) q43 :); have q45 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q39) q44 :);
                                                                                       have q46 := (Plot.app (@legal_gate G H D κ C κ₂ E V O v q39) (Plot.app (Plot.asLegal q14 q39) q45) :); have q47 := (Plot.app q46 (Plot.app
                                                                                       (Plot.asLegal q24 q39) q43) :); have q50 := (fun (q48 : NSA.Obj.El q39.obj) => @ZSeg.val._proof_1 0 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q22
                                                                                       (ieval q40 q48)))))) (q41 q48) :); have q51 := (@legal_auto _ _ _ q26 (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) q39 :);
                                                                                       have q52 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q39) q45 :); have q53 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q39) q52 :);
                                                                                       have q54 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q51 (Plot.app (Plot.asLegal q5 q39) q53) :); have q55 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                                       ↥(Finset.Icc ρ.1.2 ρ.2)) q54 q42 :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ q47 (fun i => ZSeg.val (q41 i))
                                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q55) :); have q57 := (Plot.app (Plot.app (Plot.asLegal q18 q39) q44) q42 :); (Plot.app q56 q57 :) :);
                                                                                       have q59 := (@plot_fun q21 (fun i => NSA.Obj.El (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q22 i))))))) (fun i x => Sector V) q6 q19 (fun i =>
                                                                                       instLawElInternalSpaceDyn (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q16 (ieval q22 i))))))) (fun i x => Sector.instLawProdZoneSpace) (fun i j => gate v
                                                                                       (q13 (ieval q16 (ieval q22 i))) (q23 i) (ZSeg.val j) (q17 (ieval q22 i) j)) q58 :); (Plot.app q38 q59 :) :); (@plot_fun q15 (fun i => NSA.Obj.El
                                                                                       (fixed ℤ)) (fun i x => Sector V) q6 q19 (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sector.instLawProdZoneSpace) (fun
                                                                                       (i : NSA.Obj.El q15.obj) => fun (x35 : NSA.Obj.El (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 (q4 (ieval q8 (ieval q12 (ieval q16 i))))) (q64 (q9
                                                                                       (ieval q12 (ieval q16 i)))) (fun j => gate v (q13 (ieval q16 i)) x35 (ZSeg.val j) (q17 i j))) q60 :) :); (@plot_fun q11 (fun i => NSA.Obj.El (ZSeg 0 (q4
                                                                                       (ieval q8 (ieval q12 i)))) → Sector V) (fun i x => NSA.Obj.El (fixed ℤ) → Sector V) q20 q20 (fun i => instLawForallHom) (fun i x => instLawForallHom)
                                                                                       (fun (i : NSA.Obj.El q11.obj) => fun (z : NSA.Obj.El (ZSeg 0 (q4 (ieval q8 (ieval q12 i)))) → Sector V) => fun (x32 : NSA.Obj.El (fixed ℤ)) =>
                                                                                       @Sector.join H κ₂ E V (ZSeg 0 (q4 (ieval q8 (ieval q12 i)))) (q64 (q9 (ieval q12 i))) (fun j => gate v (q13 i) x32 (ZSeg.val j) (z j))) q66 :) :);
                                                                                       (@plot_fun q7 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => (NSA.Obj.El (ZSeg 0 (q4 (ieval q8 i))) → Sector V) → NSA.Obj.El (fixed ℤ) → Sector V) q6 q69
                                                                                       (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q7.obj) => fun (n : NSA.Obj.El (fixed ℤ)) => fun
                                                                                       (z : NSA.Obj.El (ZSeg 0 (q4 (ieval q8 i))) → Sector V) => fun (x30 : NSA.Obj.El (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 (q4 (ieval q8 i))) (q64
                                                                                       (q9 i)) (fun j => gate v n x30 (ZSeg.val j) (z j))) q68 :) :); (@plot_fun q2 (fun i => FitsZ G (q4 i)) (fun i x => NSA.Obj.El (fixed ℤ) → (NSA.Obj.El
                                                                                       (ZSeg 0 (q4 i)) → Sector V) → NSA.Obj.El (fixed ℤ) → Sector V) (trivialSpace Unit) q72 (fun i => instLawTrivialSpaceUnit (FitsZ G (q4 i))) (fun i x =>
                                                                                       instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun (cap : FitsZ G (q4 i)) => fun (n : NSA.Obj.El (fixed ℤ)) => fun (z : NSA.Obj.El (ZSeg 0
                                                                                       (q4 i)) → Sector V) => fun (x28 : NSA.Obj.El (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 (q4 i)) (q64 cap) (fun j => gate v n x28 (ZSeg.val j)
                                                                                       (z j))) q71 :) :); (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => FitsZ G x → NSA.Obj.El (fixed ℤ) → (NSA.Obj.El
                                                                                                             (ZSeg 0 x) → Sector V) → NSA.Obj.El (fixed ℤ) → Sector V) q6 (Space.hom (trivialSpace Unit) q72) (fun i =>
                                                                                                             instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) =>
                                                                                                             fun {N : NSA.Obj.El (fixed ℤ)} => fun (cap : FitsZ G N) => fun (n : NSA.Obj.El (fixed ℤ)) => fun (z : NSA.Obj.El
                                                                                                             (ZSeg 0 N) → Sector V) => fun (x25 : NSA.Obj.El (fixed ℤ)) => @Sector.join H κ₂ E V (ZSeg 0 N) (q64 cap) (fun j => gate v n x25
                                                                                                             (ZSeg.val j) (z j))) q74 :))

theorem ready_gate {n} (p : 0 ≤ n) (j a) : v.Ready n (fun i => v.gate n i j a) where
  leg := by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (legal_gate v J) (legal_auto n J)) a_1) (legal_auto j J)) (legal_auto a J)
  below lo := if_pos lo
  above hi := by rw [gate, if_neg (not_le_of_gt (p.trans_lt hi)), if_neg
    (fun h => not_le_of_gt hi (h.1.trans h.2))]
  anti i k e := by
    simp only [gate]
    by_cases lo : i ≤ 0
    · rw [if_pos lo]; split; exact le_rfl; split
      · exact sup_le inf_le_right v.ord
      · exact v.ord
    rw [if_neg lo,if_neg (fun h => lo (e.trans h))]
    split
    · next h => rw [if_pos ⟨e.trans h.1,h.2⟩]
    · split; exact le_sup_right; exact le_rfl

theorem le_form (n z i j) :
    v.gate n i (ZSeg.val j) (z j) ≤ v.form cap n z i := by
  have := (cap.mono v.fine).seg
  exact Sector.le_join (fun k => v.gate n i (ZSeg.val k) (z k)) j

theorem ready_form {n} (p : 0 ≤ n) {z} (lz : Legal z) : v.Ready n (v.form cap n z) := by
  have := (cap.mono v.fine).seg
  let j := ZSeg.mk 0 le_rfl cap.nn
  unfold form
  exact {
    leg := by (set_option backward.isDefEq.respectTransparency false in
               let q7 := ZSeg 0 N
               have q11 := FitsZ.seg (FitsZ.mono cap (@fine G H κ C κ₂ E D V O v))
               have q24 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℤ) × ℤ)))
               exact fun (q1 : Probe) => have q30 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℤ)) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (@Obj.instAllLegal H κ₂ E) V q2 :);
                 have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q7 q2 :); have q9 := (Plot.app (Plot.app (@Sector.legal_join H κ₂ E q2) q6) q8 :); have q12 := (plot_proof (fun (q10 : NSA.Obj.El q2.obj) =>
                 q11) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q2.obj) => q11) q12 :); have q28 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q2.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El q7)
                 (q17 : Plot q16) => have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) n q14 :); have q19 := (Plot.app (@legal_gate G H D κ C κ₂ E V O v q14) q18 :); have q20 := (Plot.app
                 (@legal_ieval_const q14.obj q2.obj q15 q14) (plot_id q14) :); have q21 := (Plot.app q19 (Plot.app (Plot.asLegal q5 q14) q20) :); have q23 := (fun (q22 : NSA.Obj.El q14.obj) => @ZSeg.val._proof_1 0 N (q16 q22) :);
                 have q25 := (@legal_auto _ _ _ q24 (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) q14 :);
                 have q26 := (Transfer.Prog.plot_push _ (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) q25 q17 :); have q27 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun i => ZSeg.val (q16 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q26) :); (Plot.app q27
                 (Plot.app (lz q14) q17) :) :); have q29 := (@plot_fun q2 (fun i => NSA.Obj.El q7) (fun i x => Sector V) (internalSpace Dyn) (Space.prod E.zoneSpace E.zoneSpace) (fun i => instLawElInternalSpaceDyn q7) (fun i x =>
                 Sector.instLawProdZoneSpace) (fun i j => gate v n (q4 i) (ZSeg.val j) (z j)) q28 :); (Plot.app q13 q29 :) :);
                 (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Sector V) (internalSpace Dyn) (Space.prod E.zoneSpace E.zoneSpace) (fun i => instLawElInternalSpaceDyn (fixed ℤ)) (fun i x => Sector.instLawProdZoneSpace)
                    (fun i i_1 => Sector.join fun j => gate v n i_1 (ZSeg.val j) (z j)) q30 :))
    anti _ _ e := Sector.join_le (lx := by rename_i p4_1 p4_2; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_gate v J) (legal_auto n J)) (legal_auto p4_2 J)) (Transfer.Prog.plot_read
                                             ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2))
                                             (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) a))) (Plot.app (lz J) a)) (fun k =>
      le_trans ((v.ready_gate p _ _).anti e)
      (v.le_form cap n z _ k))
    below lo := le_antisymm (Sector.join_le (lx := by rename_i p4_1; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_gate v J) (legal_auto n J)) (legal_auto p4_1 J)) (Transfer.Prog.plot_read
                                                        ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2))
                                                        (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) a))) (Plot.app (lz J) a))
      (fun _ => ((v.ready_gate p _ _).below lo).le))
      (le_trans ((v.ready_gate p _ _).below lo).ge (v.le_form cap n z _ j))
    above hi := le_antisymm (Sector.join_le (lx := by rename_i p4_1; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_gate v J) (legal_auto n J)) (legal_auto p4_1 J)) (Transfer.Prog.plot_read
                                                        ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2))
                                                        (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) a))) (Plot.app (lz J) a))
      (fun _ => ((v.ready_gate p _ _).above hi).le))
      (le_trans ((v.ready_gate p _ _).above hi).ge (v.le_form cap n z _ j))
  }

variable {v} {n : ℤˢ} {x : ℤˢ → V.Sector}

theorem gate_of {a : V.Sector} (l : v.south ≤ a) (u : a ≤ v.north) (i j) (p : 0 < i) :
    v.gate n i j a = if i ≤ j ∧ j ≤ n then a else v.south := by
  rw [gate,if_neg (not_le.mpr p),inf_eq_left.mpr u,sup_eq_left.mpr l]

theorem Ready.form_eq (r : v.Ready n x) (p : 0 ≤ n) (s : n ≤ N) :
    v.form cap n (fun j => x (ZSeg.val j)) = x := by
  have lx : Legal x := r.leg
  have := (cap.mono v.fine).seg
  have h := v.ready_form cap p (z := fun j => x (ZSeg.val j)) (by exact fun I => plot_fun fun J r x_1 a => Plot.app (lx J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ)
    (fixed ℤ) Transfer.Prog.empty 0) N) J) a)))
  funext i
  rcases le_or_gt i 0 with lo|lo
  · rw [h.below lo,r.below lo]
  rcases lt_or_ge n i with hi|hi
  · rw [h.above hi,r.above hi]
  apply le_antisymm
  · refine Sector.join_le (lx := by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_gate v J) (legal_auto n J)) (legal_auto i J)) (Transfer.Prog.plot_read
                                      ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) a))) (Plot.app (lx J) (Transfer.Prog.plot_read
      ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) a)))) ?_
    intro j
    rw [gate_of (r.lower _) (r.upper _) _ _ lo]
    split
    · next e => exact r.anti e.1
    · exact r.lower i
  · apply le_trans _ (v.le_form cap _ _ _ (ZSeg.mk i lo.le (hi.trans s)))
    rw [ZSeg.val_mk,gate_of (r.lower _) (r.upper _) _ _ lo,if_pos ⟨le_rfl,hi⟩]

theorem tight_gate {a : V.Sector} (t : v.Tight a) (n i j) : v.Tight (v.gate n i j a) := by
  unfold gate
  split
  · exact v.tight_north
  split
  · exact v.tight_sup (v.tight_inf t v.tight_north) v.tight_south
  · exact v.tight_south

end OAI.NumberTheory.RankCircuits.XTR.Vertical
