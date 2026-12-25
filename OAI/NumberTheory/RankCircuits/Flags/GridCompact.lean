-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Combine
public import OAI.NumberTheory.RankCircuits.HX.Compact

/-!
# Repairs on a fixed grain

Previous compactness method unavailable with sparse probes.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

abbrev Arrays (V : C.Obj) := {u : ℝˢ → V.Sub // Legal u}

def repair (s : Grain G) (u : Arrays V) : V.Flag :=
  span (lw := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) a))
    (lu := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto (fixed ℝ) J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ =>
                ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ))
                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) a))) (legal_auto (Grain.lo s) J)) (legal_auto ⊤ J) (Plot.app (plot_val (legal_auto u J))
    (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) a)))) s.weight
    (fun i => if s.weight i = s.lo then ⊤ else u.1 (s.weight i))
    Grain.weight_mod (by
      rw [← top_le_iff]
      obtain ⟨i,e⟩ := Grain.exists_weight_eq s.lo_mem
      exact le_trans (by rw [if_pos e]) (Sub.le_join _ i))

set_option maxRecDepth 100000 in
theorem legal_repair : Legal (@repair G κ C) := by unfold repair; (set_option backward.isDefEq.respectTransparency false in
                                                                            let q10 := internalSpace Dyn
                                                                            let q15 := Space.hom q10 C.zoneSpace
                                                                            let q16 := fixed ℝ
                                                                            have q20 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                            let q21 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q16
                                                                            let q27 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                                            let q29 := fun (ρ : Sigma q27) => Subtype ρ.2
                                                                            have q102 := @Grain.instSmallIndex G
                                                                            have q148 := @Grain.instNonemptyElIndex G
                                                                            have q149 := @Grain.weight_mod G
                                                                            have q164 := fun {q150 : HX.Obj C} (q151 : Grain G) (q152 : Arrays q150) => have q153 := (@Grain.instSmallIndex G q151 :); have q154 := (@top_le_iff
                                                                              (Obj.Sub q150) Sub.instPartialOrder Sub.instBoundedOrder.toOrderTop (Sub.join fun i => if Grain.weight q151 i = Grain.lo q151 then ⊤ else q152.val
                                                                              (Grain.weight q151 i)) :); have q155 := (@congrArg _ Prop _ _ (fun _a => _a) (Eq.symm (propext q154)) :); have q160 := (@le_refl
                                                                              (Obj.Sub q150) Sub.instPartialOrder.toPreorder ⊤ :); have q162 := (fun (q156 : NSA.Obj.El (Grain.index q151)) (q157 : Grain.weight q151 q156 = Grain.lo q151) =>
                                                                              have q158 := (@if_pos _ (LinearOrder.toDecidableEq (Grain.weight q151 q156) (Grain.lo q151)) q157 (Obj.Sub q150) ⊤ (q152.val (Grain.weight q151 q156)) :);
                                                                              have q159 := (id (@congrArg _ Prop _ _ (fun _a => ⊤ ≤ _a) q158) :); have q161 := (@Sub.le_join _ κ C _ q153 q150 (fun i =>
                                                                              if Grain.weight q151 i = Grain.lo q151 then ⊤ else q152.val (Grain.weight q151 i)) q156 :); (le_trans (Eq.mpr q159 q160) q161 :) :);
                                                                              have q163 := (@Exists.casesOn _ _ (fun x => ⊤ ≤ Sub.join fun i => if Grain.weight q151 i = Grain.lo q151 then ⊤ else q152.val (Grain.weight q151 i))
                                                                              (Grain.exists_weight_eq (@Grain.lo_mem G q151)) q162 :); (Eq.mpr (id q155) q163 :)
                                                                            have q178 := fun (q165 : Grain G) (q166 : Probe) => have q176 := (fun (q167 : Probe) (q168 : NSA.Obj.El (Arr q167.obj q166.obj))
                                                                              (q169 : NSA.Obj.El q167.obj → NSA.Obj.El (Grain.index q165)) (q170 : Plot q169) => have q173 := (fun (q171 : NSA.Obj.El q167.obj) => @ival._proof_1 q16
                                                                              (HFinset.pred q165.points) (q169 q171) :); have q174 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q27)))) (Transfer.Prog.push
                                                                              ((_ : PUnit.{1}) × Type) q27 (IPred q16) q21 (HFinset.pred q165.points)) q167 :); have q175 := (@Transfer.Prog.plot_push _ _ q29 (fun i => ISub
                                                                              (HFinset.pred q165.points)) _ _ q174 q170 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q173 q175 :) :);
                                                                              (@plot_fun q166 (fun i => NSA.Obj.El (Grain.index q165)) (fun i x => NSA.Obj.El q16) q10 q10 (fun i => instLawElInternalSpaceDyn (Grain.index q165)) (fun i x =>
                                                                                 instLawElInternalSpaceDyn q16) (fun i i_1 => ival i_1) q176 :)
                                                                            have q200 := fun {q179 : HX.Obj C} (q180 : Grain G) (q181 : Arrays q179) (q182 : Probe) => have q196 := (@instAllLegalSubtypeLegal
                                                                              (NSA.Obj.El q16 → Obj.Sub q179) q15 instLawForallHom :); have q198 := (fun (q183 : Probe) (q184 : NSA.Obj.El (Arr q183.obj q182.obj))
                                                                              (q185 : NSA.Obj.El q183.obj → NSA.Obj.El (Grain.index q180)) (q186 : Plot q185) => have q187 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                              (GermKit.U.standard Type)) q16 q183 :); have q190 := (fun (q188 : NSA.Obj.El q183.obj) => @ival._proof_1 q16 (HFinset.pred q180.points) (q185 q188) :);
                                                                              have q191 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q27)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q27 (IPred q16) q21
                                                                              (HFinset.pred q180.points)) q183 :); have q192 := (@Transfer.Prog.plot_push _ _ q29 (fun i => ISub (HFinset.pred q180.points)) _ _ q191 q186 :);
                                                                              have q193 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q183) q187) (fun i => Grain.weight q180 (q185 i))
                                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q190 q192) :); have q194 := (@legal_auto _ _ _ (NSA.instAllLegalEl q16) (Grain.lo q180) q183 :);
                                                                              have q195 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C q179) ⊤ q183 :); have q197 := (@Plot.app _ _ _ _ _ _ _ _ (plot_val (@legal_auto _ _ _ q196 q181 q183))
                                                                              (fun i => Grain.weight q180 (q185 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q190 q192) :); (plot_ite (Plot.app q193 q194) q195 q197 :) :);
                                                                              (@plot_fun q182 (fun i => NSA.Obj.El (Grain.index q180)) (fun i x => Obj.Sub q179) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Grain.index q180))
                                                                                 (fun i x => Sub.instLawZoneSpace) (fun i i_1 => if Grain.weight q180 i_1 = Grain.lo q180 then ⊤ else q181.val (Grain.weight q180 i_1)) q198 :)
                                                                            let q203 := Space.hom q15 (space C)
                                                                            exact fun (q1 : Probe) => have q205 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                              have q202 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → Grain G) (q9 : Plot q8) => have q147 := (fun (q11 : Probe)
                                                                              (q12 : NSA.Obj.El (Arr q11.obj q6.obj)) (q13 : (j : NSA.Obj.El q11.obj) → Arrays (q4 (ieval q7 (ieval q12 j)))) (q14 : Plot q13) => have q17 := (Plot.app
                                                                              (@legal_ieval_const q11.obj q6.obj q12 q11) (plot_id q11) :); have q18 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q11) q17 :); have q19 := (Plot.app
                                                                              (@legal_span G κ C q11) (Plot.app (Plot.asLegal q5 q11) q18) :); have q24 := (fun (q22 : NSA.Obj.El q11.obj) => @HFinset.pred._proof_1 q16 ((q8
                                                                              (ieval q12 q22)).points) :); have q25 := (Plot.app (@Grain.legal_points G q11) (Plot.app (Plot.asLegal q9 q11) q17) :); have q26 := (Transfer.Prog.plot_push _
                                                                              (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q20 q21 q11) q25 :); have q28 := (@Transfer.Prog.plot_push _ _ q27 _ _ (fun i => HFinset.pred (q8 (ieval q12 i)).points)
                                                                              (@legal_auto _ _ _ q20 q21 q11) (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q26) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun i => Grain.index (q8
                                                                              (ieval q12 i))) (Transfer.Prog.plot_readType _ q29 q28) :); have q32 := (fun (q31 : NSA.Obj.El q11.obj) => @Grain.instSmallIndex G (q8 (ieval q12 q31)) :);
                                                                              have q33 := (@Plot.app _ _ _ _ _ _ _ _ q30 q32 (plot_proof q32) :); have q36 := (fun (q34 : NSA.Obj.El q11.obj) => @Grain.instNonemptyElIndex G (q8
                                                                              (ieval q12 q34)) :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ q33 q36 (plot_proof q36) :); have q54 := (fun (q38 : Probe) (q39 : NSA.Obj.El (Arr q38.obj q11.obj))
                                                                              (q40 : (j : NSA.Obj.El q38.obj) → NSA.Obj.El (Grain.index (q8 (ieval q12 (ieval q39 j))))) (q41 : Plot q40) => have q44 := (fun (q42 : NSA.Obj.El q38.obj) =>
                                                                              @ival._proof_1 q16 (HFinset.pred (q8 (ieval q12 (ieval q39 q42))).points) (q40 q42) :); have q47 := (fun (q45 : NSA.Obj.El q38.obj) => @HFinset.pred._proof_1 q16
                                                                              ((q8 (ieval q12 (ieval q39 q45))).points) :); have q48 := (Plot.app (@legal_ieval_const q38.obj q11.obj q39 q38) (plot_id q38) :); have q49 := (Plot.app
                                                                              (@legal_ieval_const q11.obj q6.obj q12 q38) q48 :); have q50 := (Plot.app (@Grain.legal_points G q38) (Plot.app (Plot.asLegal q9 q38) q49) :);
                                                                              have q51 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q20 q21 q38) q50 :); have q52 := (@Transfer.Prog.plot_push _ _ q27 _ _ (fun i =>
                                                                              HFinset.pred (q8 (ieval q12 (ieval q39 i))).points) (@legal_auto _ _ _ q20 q21 q38) (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q51) :);
                                                                              have q53 := (@Transfer.Prog.plot_push _ _ q29 (fun i => ISub (HFinset.pred (q8 (ieval q12 (ieval q39 i))).points)) _ _ q52 q41 :);
                                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q53 :) :); have q55 := (@plot_fun q11 (fun i => NSA.Obj.El (Grain.index (q8 (ieval q12 i)))) (fun i x =>
                                                                              NSA.Obj.El q16) q10 q10 (fun i => instLawElInternalSpaceDyn (Grain.index (q8 (ieval q12 i)))) (fun i x => instLawElInternalSpaceDyn q16) (fun i i_1 =>
                                                                              ival i_1) q54 :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ q37 (fun i => Grain.weight (q8 (ieval q12 i))) q55 :); have q84 := (fun (q57 : Probe) (q58 : NSA.Obj.El
                                                                              (Arr q57.obj q11.obj)) (q59 : (j : NSA.Obj.El q57.obj) → NSA.Obj.El (Grain.index (q8 (ieval q12 (ieval q58 j))))) (q60 : Plot q59) =>
                                                                              have q61 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) q16 q57 :); have q64 := (fun (q62 : NSA.Obj.El q57.obj) => @ival._proof_1 q16
                                                                              (HFinset.pred (q8 (ieval q12 (ieval q58 q62))).points) (q59 q62) :); have q67 := (fun (q65 : NSA.Obj.El q57.obj) => @HFinset.pred._proof_1 q16 ((q8 (ieval q12
                                                                              (ieval q58 q65))).points) :); have q68 := (Plot.app (@legal_ieval_const q57.obj q11.obj q58 q57) (plot_id q57) :); have q69 := (Plot.app
                                                                              (@legal_ieval_const q11.obj q6.obj q12 q57) q68 :); have q70 := (Plot.app (@Grain.legal_points G q57) (Plot.app (Plot.asLegal q9 q57) q69) :);
                                                                              have q71 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q20 q21 q57) q70 :); have q72 := (@Transfer.Prog.plot_push _ _ q27 _ _ (fun i =>
                                                                              HFinset.pred (q8 (ieval q12 (ieval q58 i))).points) (@legal_auto _ _ _ q20 q21 q57) (@Transfer.Prog.plot_read _ _ _ _ _ _ q67 q71) :);
                                                                              have q73 := (@Transfer.Prog.plot_push _ _ q29 (fun i => ISub (HFinset.pred (q8 (ieval q12 (ieval q58 i))).points)) _ _ q72 q60 :);
                                                                              have q74 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_internal_eq q57) q61) (fun i => Grain.weight (q8 (ieval q12 (ieval q58 i))) (q59 i))
                                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q73) :); have q77 := (fun (q75 : NSA.Obj.El q57.obj) => @Grain.lo._proof_1 G (q8 (ieval q12 (ieval q58 q75))) :);
                                                                              have q78 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q57 :); have q79 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                              Finset ℝ) q78 q70 :); have q80 := (@Plot.app _ _ _ _ _ _ _ _ q74 (fun i => Grain.lo (q8 (ieval q12 (ieval q58 i))))
                                                                              (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q79) :); have q81 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q57) q69 :); have q82 := (Plot.app
                                                                              (@Sub.legal_top G κ C q57) (Plot.app (Plot.asLegal q5 q57) q81) :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ (plot_val (Plot.app (Plot.asLegal q14 q57) q68))
                                                                              (fun i => Grain.weight (q8 (ieval q12 (ieval q58 i))) (q59 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q73) :); (plot_ite q80 q82 q83 :) :);
                                                                              have q85 := (@plot_fun q11 (fun i => NSA.Obj.El (Grain.index (q8 (ieval q12 i)))) (fun i x => Obj.Sub (q4 (ieval q7 (ieval q12 i)))) q10 C.zoneSpace (fun i =>
                                                                              instLawElInternalSpaceDyn (Grain.index (q8 (ieval q12 i)))) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => if Grain.weight (q8 (ieval q12 i)) i_1 = Grain.lo (q8
                                                                              (ieval q12 i)) then ⊤ else (q13 i).val (Grain.weight (q8 (ieval q12 i)) i_1)) q84 :); have q87 := (fun (q86 : NSA.Obj.El q11.obj) => @Grain.weight_mod G (q8
                                                                              (ieval q12 q86)) :); have q88 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q56 q85) q87 (@plot_proof q11 _ q87) :);
                                                                              have q103 : (∀ (q89 : NSA.Obj.El q11.obj), (Sub.join fun i => if Grain.weight (q8 (ieval q12 q89)) i = Grain.lo (q8 (ieval q12 q89)) then ⊤ else (q13 q89).val
                                                                                (Grain.weight (q8 (ieval q12 q89)) i)) = ⊤) := (fun (q89 : NSA.Obj.El q11.obj) => let q90 := (q8 (ieval q12 q89) :);
                                                                              have q91 := (@Grain.instSmallIndex G q90 :); have q92 := (@top_le_iff (Obj.Sub (q4 (ieval q7
                                                                              (ieval q12 q89)))) Sub.instPartialOrder Sub.instBoundedOrder.toOrderTop (Sub.join fun i => if Grain.weight q90 i = Grain.lo q90 then ⊤ else (q13 q89).val
                                                                              (Grain.weight q90 i)) :); have q93 := (@congrArg _ Prop _ _ (fun _a => _a) (Eq.symm (propext q92)) :); have q97 := (@le_refl (Obj.Sub (q4 (ieval q7
                                                                              (ieval q12 q89)))) Sub.instPartialOrder.toPreorder ⊤ :); have q100 := (fun (q94 : NSA.Obj.El (Grain.index q90)) (q95 : Grain.weight q90 q94 = Grain.lo q90) =>
                                                                              have q96 := (@if_pos _ (LinearOrder.toDecidableEq (Grain.weight q90 q94) (Grain.lo q90)) q95 (Obj.Sub (q4 (ieval q7 (ieval q12 q89)))) ⊤ ((q13 q89).val
                                                                              (Grain.weight q90 q94)) :); have q98 := (Eq.mpr (id (@congrArg _ Prop _ _ (fun _a => ⊤ ≤ _a) q96)) q97 :); have q99 := (@Sub.le_join _ κ C _ q91 (q4 (ieval q7
                                                                              (ieval q12 q89))) (fun i => if Grain.weight q90 i = Grain.lo q90 then ⊤ else (q13 q89).val (Grain.weight q90 i)) q94 :); (le_trans q98 q99 :) :);
                                                                              have q101 := (@Exists.casesOn _ _ (fun x => ⊤ ≤ Sub.join fun i => if Grain.weight q90 i = Grain.lo q90 then ⊤ else (q13 q89).val (Grain.weight q90 i))
                                                                              (Grain.exists_weight_eq (@Grain.lo_mem G q90)) q100 :); (Eq.mpr (id q93) q101 :) :); have q104 := (@Plot.app _ _ _ _ _ _ _ _ q88 q103 (@plot_proof q11 _ q103) :);
                                                                              have q120 : (∀ (q105 : NSA.Obj.El q11.obj) (q106 : Probe), Plot fun (i : NSA.Obj.El q106.obj) (i_1 : NSA.Obj.El (Grain.index (q8 (ieval q12 q105)))) =>
                                                                                ival i_1) := (fun (q105 : NSA.Obj.El q11.obj) => let q110 := (Grain.index (q8 (ieval q12 q105)) :); let q113 := (HFinset.pred (q8 (ieval q12 q105)).points :);
                                                                              (fun (q106 : Probe) => have q117 := (fun (q107 : Probe) (q108 : NSA.Obj.El (Arr q107.obj q106.obj)) (q109 : NSA.Obj.El q107.obj → NSA.Obj.El q110)
                                                                              (q111 : Plot q109) => have q114 := (fun (q112 : NSA.Obj.El q107.obj) => @ival._proof_1 q16 q113 (q109 q112) :); have q115 := (@legal_auto _ _ _
                                                                              (NSA.instAllLegalEl (fixed (Option (Sigma q27)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q27 (IPred q16) q21 q113) q107 :);
                                                                              have q116 := (@Transfer.Prog.plot_push _ _ q29 (fun i => ISub q113) _ _ q115 q111 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q114 q116 :) :); (@plot_fun q106
                                                                              (fun i => NSA.Obj.El q110) (fun i x => NSA.Obj.El q16) q10 q10 (fun i => instLawElInternalSpaceDyn q110) (fun i x => instLawElInternalSpaceDyn q16) (fun i i_1 =>
                                                                              ival i_1) q117 :) :) :); have q121 := (@Plot.app _ _ _ _ _ _ _ _ q104 q120 (@plot_proof q11 _ q120) :);
                                                                              have q145 : (∀ (q122 : NSA.Obj.El q11.obj) (q123 : Probe), Plot fun (i : NSA.Obj.El q123.obj) (i_1 : NSA.Obj.El (Grain.index (q8 (ieval q12 q122)))) =>
                                                                                if Grain.weight (q8 (ieval q12 q122)) i_1 = Grain.lo (q8 (ieval q12 q122)) then ⊤ else (q13 q122).val (Grain.weight (q8 (ieval q12 q122)) i_1)) := (fun
                                                                              (q122 : NSA.Obj.El q11.obj) => let q127 := (q8 (ieval q12 q122) :); let q128 := (Grain.index q127 :); let q132 := (HFinset.pred q127.points :);
                                                                              have q138 := (@Sub.instAllLegal G κ C (q4 (ieval q7 (ieval q12 q122))) :); (fun (q123 : Probe) => have q142 := (fun (q124 : Probe) (q125 : NSA.Obj.El
                                                                              (Arr q124.obj q123.obj)) (q126 : NSA.Obj.El q124.obj → NSA.Obj.El q128) (q129 : Plot q126) => have q130 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                              (GermKit.U.standard Type)) q16 q124 :); have q133 := (fun (q131 : NSA.Obj.El q124.obj) => @ival._proof_1 q16 q132 (q126 q131) :); have q134 := (@legal_auto _ _ _
                                                                              (NSA.instAllLegalEl (fixed (Option (Sigma q27)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q27 (IPred q16) q21 q132) q124 :);
                                                                              have q135 := (@Transfer.Prog.plot_push _ _ q29 (fun i => ISub q132) _ _ q134 q129 :); have q136 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                              (legal_internal_eq q124) q130) (fun i => Grain.weight q127 (q126 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q133 q135) :); have q137 := (@legal_auto _ _ _
                                                                              (NSA.instAllLegalEl q16) (Grain.lo q127) q124 :); have q139 := (@legal_auto _ _ _ (@instAllLegalSubtypeLegal _ q15 _) (q13 q122) q124 :);
                                                                              have q140 := (@Plot.app _ _ _ _ _ _ _ _ (plot_val q139) (fun i => Grain.weight q127 (q126 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q133 q135) :); (plot_ite
                                                                              (Plot.app q136 q137) (@legal_auto _ _ _ q138 ⊤ q124) q140 :) :); (@plot_fun q123 (fun i => NSA.Obj.El q128) (fun i x => Obj.Sub (q4 (ieval q7
                                                                              (ieval q12 q122)))) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn q128) (fun i x => Sub.instLawZoneSpace) (fun i i_1 =>
                                                                              if Grain.weight q127 i_1 = Grain.lo q127 then ⊤ else (q13 q122).val (Grain.weight q127 i_1)) q142 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q121 q145
                                                                              (@plot_proof q11 _ q145) :) :); (@plot_fun q6 (fun i => Arrays (q4 (ieval q7 i))) (fun i x => Flag (q4 (ieval q7 i))) q15 (space C) (fun i => instLawSubtype
                                                                              fun u => Legal u) (fun i x => instLawSpace) (fun i u => span (Grain.weight (q8 i)) (fun i_1 => if Grain.weight (q8 i) i_1 = Grain.lo (q8 i) then ⊤ else u.val
                                                                              (Grain.weight (q8 i) i_1)) q149 (q164 (q8 i) u) (q178 (q8 i)) (q200 (q8 i) u)) q147 :) :); (@plot_fun q2 (fun i => Grain G) (fun i x => Arrays (q4 i) → Flag
                                                                              (q4 i)) q10 q203 (fun i => Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i s u => span (Grain.weight s) (fun i_1 =>
                                                                              if Grain.weight s i_1 = Grain.lo s then ⊤ else u.val (Grain.weight s i_1)) q149 (q164 s u) (q178 s) (q200 s u)) q202 :) :);
                                                                              (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Grain G → Arrays x → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G κ C)
                                                                                 (@zoneSpace G κ C))) (Space.hom q10 q203) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} s u => span (Grain.weight s)
                                                                                 (fun i => if Grain.weight s i = Grain.lo s then ⊤ else u.val (Grain.weight s i)) q149 (q164 s u) (q178 s) (q200 s u)) q205 :))

theorem repair_on (s : Grain G) (u : Arrays V) : (repair s u).On s := by
  unfold repair
  exact span_on Grain.weight_mem

theorem On.repair {s : Grain G} {X : V.Flag} (hx : X.On s) :
    repair s ⟨X.cut,X.legal⟩ = X := by
  unfold Flag.repair
  apply le_antisymm
  · rw [span_le]; intro i
    split
    · rw [hx.low (le_of_eq ‹_›)]
    · exact le_rfl
  · apply hx.le_of
    intro t e
    apply (show ∀ {a b : V.Sub}, (∀ p, b ≤ p → a ≤ p) → a ≤ b from fun h => h _ le_rfl)
    intro p h
    rw [cut_span_le] at h
    obtain ⟨i,rfl⟩ := Grain.exists_weight_eq e
    refine le_trans ?_ (h i le_rfl)
    split
    · exact le_top
    · exact le_rfl

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
