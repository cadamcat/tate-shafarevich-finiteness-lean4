-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Rich.Glue
public import OAI.NumberTheory.RankCircuits.Rich.Zone
public import OAI.NumberTheory.RankCircuits.Flags.Flag

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

def rspace (C : HX G κ) : RSpace where
  carrier := Σ V : C.Obj, V.Flag
  live z := Petit (fun i => (z i).1) ∧ Richly (fun i => (z i).2.cut) ∧
    ∃ s, Petit s ∧ ∀ i, (z i).2.On (s i)
  pull f h hf :=
    let ⟨ha,hx,s,hs,e⟩ := h
    ⟨ha.pull f hf,hx.pull f hf,_,hs.pull f hf,fun i => e _⟩
  split p z l r := by
    obtain ⟨a,c,s,hs,es⟩ := l; obtain ⟨b,d,t,ht,et⟩ := r
    obtain ⟨_,rfl,rfl⟩ := reunite (fun _ => Grain G) p s t
    exact ⟨.split p a b, .split p c d,_,.split p hs ht,ival_cover p es et⟩

instance {V : C.Obj} : RLaw V.Flag (rspace C) := ⟨fun x => ⟨_,x⟩⟩

theorem petit_ambient (h : Richly x) : Petit v := h.live.1

theorem rich_cut (h : Richly x) : Richly (fun i => (x i).cut) :=
  h.live.2.1

theorem rich_cut_apply {t} (h : Richly x) (ht : Petit t) :
    Richly (fun i => (x i).cut (t i)) := (rich_cut h).eval ht

theorem petit_grain (h : Richly x) :
    ∃ s, Petit s ∧ ∀ i, (x i).On (s i) := h.live.2.2

theorem rich_of (s : I → Grain G) (on : ∀ i, (x i).On (s i))
    (hx : Richly (fun i t => (x i).cut t))
    (hv : Petit v) (hs : Petit s) :
    Richly x := by
  change Richly (fun i => (x i).cut) at hx
  refine ⟨legal_fun fun P r hr => ?_,hv,hx,s,hs,on⟩
  exact plot_of _ (fun i => on (r i)) (hx.legal.map hr) (hs.pull _ hr.internal).legal

theorem rich_make {s : I → Grain G} {f : ∀ i, ℝˢ → (v i).Sub}
    {h : ∀ i, Grained (f i) (s i)} {l : ∀ i, Legal (f i)}
    (hv : Petit v) (hs : Petit s) (hf : Richly (fun i t => f i t)) :
    Richly (fun i => make (s i) (f i) (h i) (l i)) :=
  rich_of (hv := by (set_option backward.isDefEq.respectTransparency false in
          exact hv)) (hs := by (set_option backward.isDefEq.respectTransparency false in
          exact hs)) s (fun i => h i) hf

theorem rich_petit [C.Wealth] (hv : Petit v) (hx : Petit x) :
    Richly x := by
  (suffices q0 : ∀ (P : Probe) (r : NSA.Obj.El (Arr P.obj I)) (f : NSA.Obj.El (Arr I P.obj)), Richly fun i => x (ieval r (ieval f i)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) => trivial
      have q4 := OnKernel.and (Petit.knotted hx) (OnKernel.all q3)
      have q5 := OnKernel.factor (OnKernel.and (@Petit.knotted I _ _ _ v hv) q4)
      have q24 := fun (q6 : Probe) (q7 : ∃ (u : NSA.Obj.El (Arr q6.obj I)) (r : NSA.Obj.El (Arr I q6.obj)), ∀ (i : NSA.Obj.El I), v (ieval u (ieval r i)) ≍ v i ∧ x (ieval u (ieval r i)) ≍ x i ∧ True) => have q23 := (fun (q8 : NSA.Obj.El
        (Arr q6.obj I)) (q9 : ∃ r, ∀ (i : NSA.Obj.El I), v (ieval q8 (ieval r i)) ≍ v i ∧ x (ieval q8 (ieval r i)) ≍ x i ∧ True) => have q22 := (fun (q10 : NSA.Obj.El (Arr I q6.obj)) (q11 : ∀ (i : NSA.Obj.El I), v (ieval q8
        (ieval q10 i)) ≍ v i ∧ x (ieval q8 (ieval q10 i)) ≍ x i ∧ True) => have q16 := (fun (q12 : (i : NSA.Obj.El I) → Flag (v (ieval q8 (ieval q10 i)))) (q13 : (i : NSA.Obj.El I) → Flag (v (ieval q8 (ieval q10 i)))) (q14 : q12 ≍ q13) =>
        @Eq.ndrec ((i : NSA.Obj.El I) → Flag (v (ieval q8 (ieval q10 i)))) q12 (fun x' => Richly q12 ≍ Richly x') (@HEq.refl Prop (Richly q12)) q13 (eq_of_heq q14) :); have q18 := (hoistAux (fun (q17 : NSA.Obj.El I) => And.left
        (q11 q17)) :); have q20 := (fun (q19 : NSA.Obj.El I) => And.left (And.right (q11 q19)) :); have q21 := (@Eq.ndrec (NSA.Obj.El I → HX.Obj C) (fun i => v (ieval q8 (ieval q10 i))) (fun v' => ∀ (x : (i : NSA.Obj.El I) → Flag (v
        (ieval q8 (ieval q10 i)))) (x' : (i : NSA.Obj.El I) → Flag (v' i)), x ≍ x' → Richly x ≍ Richly x') q16 v (eq_of_heq q18) (fun i => x (ieval q8 (ieval q10 i))) x (hoistAux q20) :); (Eq.mp (eq_of_heq q21) (q0 q6 q8 q10) :) :);
        (@Exists.casesOn _ _ (fun x_1 => Richly x) q9 q22 :) :); (@Exists.casesOn _ _ (fun x_1 => Richly x) q7 q23 :)
      exact @Exists.casesOn _ _ (fun x_1 => Richly x) q5 q24); intro P r f)
  obtain ⟨s,ls,h⟩ := grains (x := fun j => x (r j)) (by (set_option backward.isDefEq.respectTransparency false in
                                                         exact fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El P.obj) (q5 : Plot q4) => Plot.app (Petit.legal hx q2)
                                                           (Plot.app (@legal_ieval_const P.obj I r q2) q5) :); (@plot_fun q1 (fun i => NSA.Obj.El P.obj) (fun i x => Flag (v (ieval r x))) (internalSpace Dyn) (space C) (fun i =>
                                                                                                                  instLawElInternalSpaceDyn P.obj) (fun i x => instLawSpace) (fun i j => x (ieval r j)) q7 :)))
  exact rich_of (hv := by (set_option backward.isDefEq.respectTransparency false in
                have q2 := fun (q1 : NSA.Obj.El I) => @ieval._proof_1 P.obj I r (ieval f q1)
                have q3 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 I P.obj f) (@RichMeta.internal_push I _ _ _ _ _ (@isInternal_const I _ _) (@IsInternal.boxed I I _ (@IsInternal.id I)))
                have q4 := @isInternal_const I (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj I)
                  (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3) (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty P.obj) I) r)
                have q5 := @RichMeta.internal_push _ _ (fun ρ => ρ.1.1.2) _ _ (ieval f) q4 q3
                have q6 := @Boxed.internal _ _ (fun i => ieval r (ieval f i)) (@RichMeta.boxed_read _ _ _ _ _ _ q2 q5)
                exact Petit.pull hv _ q6)) (hs := by (set_option backward.isDefEq.respectTransparency false in
                have q5 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : ieval f q1 ≍ ieval f q2) => @Eq.ndrec (NSA.Obj.El P.obj) (ieval f q1) (fun a' => s (ieval f q1) ≍ s a') (@HEq.refl (Grain G) (s (ieval f q1))) (ieval f q2)
                  (eq_of_heq q3)
                have q7 := @RichMeta.boxed_read _ _ _ _ _ _ (@ieval._proof_1 I P.obj f) (@RichMeta.internal_push I _ _ _ _ _ (@isInternal_const I _ _) (@IsInternal.boxed I I _ (@IsInternal.id I)))
                have q8 := @Boxed.petit _ _ (fun (q6 : NSA.Obj.El I) => Probe.test P) (ieval f) q7 (@Knotted.const I Obj P.obj)
                have q9 := RichMeta.Knot.plug (OnKernel.all q5) (Petit.knotted q8)
                have q18 := fun (q10 : Probe) => have q16 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q10.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El I) (q14 : Plot q13) => Plot.app (ls q11) (Plot.app
                  (@legal_ieval_const I P.obj f q11) q14) :); (@plot_fun q10 (fun i => NSA.Obj.El I) (fun i x => Grain G) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                                                                 Grain.instLawInternalSpaceDyn) (fun i i_1 => s (ieval f i_1)) q16 :)
                exact Petit.of_knotted q9 q18)) _ (fun i => h (f i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1
                                                                          have q9 := fun (q1 : Probe) => have q7 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El I) (q5 : Plot q4) =>
                                                                            @legal_auto _ _ _ (NSA.instAllLegalEl (fixed Type)) (GermKit.U.standard ℝ) q2 :);
                                                                            (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i i_1 =>
                                                                               instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i i_1 => fixed ℝ) q7 :)
                                                                          have q10 := Petit.of_knotted (@Knotted.const I Obj (fixed ℝ)) q9
                                                                          have q62 := fun (q11 : Obj) (q12 : NSA.Obj.El q11 → NSA.Obj.El I) (q13 : IsInternal q12) (q14 : NSA.Obj.El q11 → NSA.Obj.El (fixed ℝ)) (q15 : Petit q14) =>
                                                                            have q17 := (fun (q16 : NSA.Obj.El q11) => @ieval._proof_1 P.obj I r (ieval f (q12 q16)) :); have q19 := (fun (q18 : NSA.Obj.El q11) => @ieval._proof_1 I P.obj f
                                                                            (q12 q18) :); have q20 := (@RichMeta.boxed_read _ _ _ _ _ _ q19 (@RichMeta.internal_push q11 _ _ _ _ q12 (@isInternal_const q11 _ _)
                                                                            (@IsInternal.boxed q11 I q12 q13)) :); have q21 := (@isInternal_const q11 (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type 3) × Type 3) × (ρ.1.2 → ρ.2))))
                                                                            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type 3) × Type 3) (fun ρ => ρ.1.2 → ρ.2) (Arr P.obj I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => Type 3)
                                                                            (GermKit.U.standard (Type 3)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty P.obj) I) r) :);
                                                                            have q22 := (@RichMeta.internal_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => ieval f (q12 i)) q21 q20 :); have q23 := (@Boxed.internal _ _ (fun i => ieval r (ieval f
                                                                            (q12 i))) (@RichMeta.boxed_read _ _ _ _ _ _ q17 q22) :); have q43 := (fun (q24 : NSA.Obj.El q11) (q25 : NSA.Obj.El q11) => let q27 := (ieval r (ieval f
                                                                            (q12 q24)) :); let q28 := (v q27 :); let q29 := (ieval r (ieval f (q12 q25)) :); fun (q26 : q28 ≍ v q29) (q30 : x q27 ≍ x q29) (q31 : q14 q24 ≍ q14 q25) =>
                                                                            have q41 := (fun (q32 : Flag q28) (q33 : Flag q28) (q34 : q32 ≍ q33) => have q39 := (fun (q35 : NSA.Obj.El (fixed ℝ)) (q36 : NSA.Obj.El (fixed ℝ))
                                                                            (q37 : q35 = q36) => @Eq.ndrec (NSA.Obj.El (fixed ℝ)) q35 (fun a' => q32.cut q35 ≍ q32.cut a') (@HEq.refl (Obj.Sub q28) (q32.cut q35)) q36 q37 :); (@Eq.ndrec _ _
                                                                            (fun self' => ∀ (a a' : NSA.Obj.El (fixed ℝ)), a = a' → q32.cut a ≍ self'.cut a') q39 _ (eq_of_heq q34) :) :); (@Eq.ndrec (HX.Obj C) q28 (fun V' =>
                                                                            ∀ (self : Flag q28) (self' : Flag V'), self ≍ self' → ∀ (a a' : NSA.Obj.El (fixed ℝ)), a = a' → self.cut a ≍ self'.cut a') q41 (v q29) (eq_of_heq q26) (x q27)
                                                                            (x q29) q30 (q14 q24) (q14 q25) (eq_of_heq q31) :) :); have q44 := (@OnKernel.all.{3} q11 (fun i j => v (ieval r (ieval f (q12 i))) ≍ v (ieval r (ieval f
                                                                            (q12 j))) → x (ieval r (ieval f (q12 i))) ≍ x (ieval r (ieval f (q12 j))) → q14 i ≍ q14 j → (x (ieval r (ieval f (q12 i)))).cut (q14 i) ≍ (x (ieval r (ieval f
                                                                            (q12 j)))).cut (q14 j)) q43 :); have q45 := (RichMeta.Knot.plug q44 (@Petit.knotted q11 _ _ _ _ (Petit.pull hv _ q23)) :); have q46 := (RichMeta.Knot.plug q45
                                                                            (Petit.knotted (Petit.pull hx _ q23)) :); have q59 := (fun (q47 : Probe) => have q57 := (fun (q48 : Probe) (q49 : NSA.Obj.El (Arr q48.obj q47.obj))
                                                                            (q50 : NSA.Obj.El q48.obj → NSA.Obj.El q11) (q51 : Plot q50) => have q52 := (Plot.app (@legal_ieval_const I P.obj f q48) (Plot.app
                                                                            (IsInternal.legal q13 q48) q51) :); have q53 := (Plot.app (Petit.legal hv q48) (Plot.app (@legal_ieval_const P.obj I r q48) q52) :); have q54 := (Plot.app
                                                                            (Petit.legal hx q48) (Plot.app (@legal_ieval_const P.obj I r q48) q52) :); have q55 := (Plot.app (Plot.app (@legal_cut G κ C q48) q53) q54 :); (Plot.app q55
                                                                            (Plot.app (Petit.legal q15 q48) q51) :) :); (@plot_fun q47 (fun i => NSA.Obj.El q11) (fun i x => Obj.Sub (v (ieval r (ieval f (q12 x)))))
                                                                            (internalSpace Dyn) C.zoneSpace (fun i => instLawElInternalSpaceDyn q11) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (x (ieval r (ieval f (q12 i_1)))).cut
                                                                            (q14 i_1)) q57 :) :); have q60 := (Petit.of_knotted (RichMeta.Knot.plug q46 (Petit.knotted q15)) q59 :);
                                                                            (@Sub.rich_petit _ _ _ qi1 _ _ _ (Petit.pull hv _ q23) q60 :)
                                                                          exact @Richly.tuple _ _ (fun i k => Obj.Sub (v (ieval r (ieval f i)))) C.zoneSpace (fun i k => Sub.instLawZoneSpace) (rzoneSpace C) (fun i k => instRLawSubRzoneSpace)
                                                                            (fun i => (x (ieval r (ieval f i))).cut) q10 q62))

theorem petit_common (hx : Richly x) (hy : Richly y) :
    ∃ s, Petit s ∧ (∀ i, (x i).On (s i)) ∧ (∀ i, (y i).On (s i)) := by
  obtain ⟨s,_,a⟩ := petit_grain hx
  obtain ⟨t,_,b⟩ := petit_grain hy
  exact ⟨fun i => s i ∪ t i, by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2
                                 have q11 := fun (q1 : NSA.Obj.El I) (q2 : NSA.Obj.El I) (q3 : s q1 ≍ s q2) (q4 : t q1 ≍ t q2) => have q9 := (fun (q5 : Grain G) (q6 : Grain G) (q7 : q5 = q6) => @Eq.ndrec _ q5 (fun a' =>
                                   s q1 ∪ q5 ≍ s q1 ∪ a') (@HEq.refl (Grain G) (s q1 ∪ q5)) q6 q7 :); (@Eq.ndrec (Grain G) (s q1) (fun a' => ∀ (a a'_1 : Grain G), a = a'_1 → s q1 ∪ a ≍ a' ∪ a'_1) q9 (s q2) (eq_of_heq q3) (t q1) (t q2)
                                                                                                         (eq_of_heq q4) :)
                                 have q12 := RichMeta.Knot.plug (OnKernel.all q11) (Petit.knotted qi1)
                                 have q22 := fun (q13 : Probe) => have q20 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q13.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q17 : Plot q16) => have q18 := (Plot.app
                                   (@Grain.legal_union G q14) (Plot.app (Petit.legal qi1 q14) q17) :); (Plot.app q18 (Plot.app (Petit.legal qi2 q14) q17) :) :);
                                   (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x => Grain G) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn I) (fun i x => Grain.instLawInternalSpaceDyn) (fun i i_1 =>
                                      s i_1 ∪ t i_1) q20 :)
                                 exact Petit.of_knotted (RichMeta.Knot.plug q12 (Petit.knotted qi2)) q22), fun i => (a i).mono Grain.subset_union_left,
    fun i => (b i).mono Grain.subset_union_right⟩

theorem rich_boxes (hx : Richly x) : ∃ b, G.Mod b ∧ 0 ≤ b ∧ ∀ i, (x i).box b := by
  obtain ⟨s,hs,h⟩ := petit_grain hx
  obtain ⟨P,r,s,l,rfl⟩ := hs.factor
  obtain ⟨b,m,p,k⟩ := Legal.exists_mod_bound (f := fun i => max (-(s i).lo) (s i).hi)
    (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
      (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => Grain.low ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app
      (Grain.legal_points J) (Plot.app (l J) ‹Plot x›))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => Grain.high ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ)
      (legal_auto Transfer.Prog.empty J) (Plot.app (Grain.legal_points J) (Plot.app (l J) ‹Plot x›)))))) (fun i => (s i).lo_mod.neg.max (s i).hi_mod)
  exact ⟨b,m,by (set_option backward.isDefEq.respectTransparency false in
                 exact Classical.byContradiction (fun (q1 : ¬0 ≤ b) => q1 p)),fun i => (h i).box.mono (le_of_abs_le (k _))⟩

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
