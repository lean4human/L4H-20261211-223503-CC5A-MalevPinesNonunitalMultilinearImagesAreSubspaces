import Target

open Function Finset

private abbrev Pt (F : Type) := Fin 3 → F
private abbrev Ev (F : Type) (m : ℕ) := (Fin m → Pt F) → Pt F

private def prodR {F : Type} [Field F] (x y : Pt F) : Pt F :=
  ![x 0 * y 0 + x 0 * y 1 + x 1 * y 0,
    x 1 * y 1 + x 1 * y 2 + x 2 * y 1,
    x 2 * y 2 + x 0 * y 2 + x 2 * y 0]

private def P {F : Type} [Field F] : Pt F := ![1,0,0]
private def R {F : Type} [Field F] : Pt F := ![0,1,0]
private def S {F : Type} [Field F] : Pt F := ![0,0,1]
private def tr {F : Type} [Field F] (x : Pt F) : F := x 0 + x 1 + x 2

private theorem prod_add_left {F : Type} [Field F] (x y z : Pt F) :
    prodR (x+y) z = prodR x z + prodR y z := by
  ext i
  fin_cases i <;> simp [prodR, Pi.add_apply] <;> ring

private theorem prod_add_right {F : Type} [Field F] (x y z : Pt F) :
    prodR x (y+z) = prodR x y + prodR x z := by
  ext i
  fin_cases i <;> simp [prodR, Pi.add_apply] <;> ring

private theorem prod_smul_left {F : Type} [Field F] (c : F) (x y : Pt F) :
    prodR (c • x) y = c • prodR x y := by
  ext i
  fin_cases i <;> simp [prodR, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem prod_smul_right {F : Type} [Field F] (c : F) (x y : Pt F) :
    prodR x (c • y) = c • prodR x y := by
  ext i
  fin_cases i <;> simp [prodR, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem tr_prod {F : Type} [Field F] (x y : Pt F) :
    tr (prodR x y) = tr x * tr y := by
  simp [tr,prodR]
  ring

private theorem prod_plane {F : Type} [Field F] (x y : Pt F) (hx : x 2=0) (hy : y 2=0) :
    prodR x y 2=0 ∧ prodR x y 1=x 1*y 1 := by simp [prodR,hx,hy]

private theorem PP {F : Type} [Field F] : prodR (P : Pt F) P = P := by
  ext i
  fin_cases i <;> simp [prodR,P]

private theorem PS {F : Type} [Field F] : prodR (P : Pt F) S = S := by
  ext i
  fin_cases i <;> simp [prodR,P,S]

private theorem SP {F : Type} [Field F] : prodR (S : Pt F) P = S := by
  ext i
  fin_cases i <;> simp [prodR,P,S]

private def mono {F : Type} [Field F] {m : ℕ} (indices : Finset (Fin m)) (f : Ev F m) : Prop :=
  ∀ family : Finset (Fin m) → Set (Ev F m),
    (∀ i : Fin m, (fun x : Fin m → Pt F => x i) ∈ family {i}) →
    (∀ left right : Finset (Fin m), ∀ g h : Ev F m,
      Disjoint left right → g ∈ family left → h ∈ family right →
      (fun x => prodR (g x) (h x)) ∈ family (left ∪ right)) →
    f ∈ family indices

private def supportLin {F : Type} [Field F] {m : ℕ} (I : Finset (Fin m)) (f : Ev F m) : Prop :=
  ∀ i : Fin m,
    if i ∈ I then
      (∀ x a b, f (update x i (a+b)) = f (update x i a)+f (update x i b)) ∧
      (∀ x (c : F) a, f (update x i (c • a)) = c • f (update x i a))
    else ∀ x a, f (update x i a)=f x

private theorem mono_support {F : Type} [Field F] {m : ℕ} {I : Finset (Fin m)}
    {f : Ev F m} (hf : mono I f) : supportLin I f := by
  classical
  apply hf (fun I => {f | supportLin I f})
  · intro i j
    by_cases h : j=i
    · subst j
      simp
    · simp [h, update_of_ne (Ne.symm h)]
  · intro L T g h hdis hg hh i
    have hl := hg i
    have hr := hh i
    have hdis' := Finset.disjoint_left.mp hdis
    by_cases hi : i ∈ L
    · have hn : i ∉ T := fun ht => hdis' hi ht
      simp only [ite_eq_left hi] at hl
      simp only [ite_eq_right hn] at hr
      simp only [mem_union,hi,true_or,ite_true]
      constructor
      · intro x a b
        rw [hl.1,hr,hr,hr,prod_add_left]
      · intro x c a
        rw [hl.2,hr,hr,prod_smul_left]
    · by_cases hj : i ∈ T
      · simp only [ite_eq_right hi] at hl
        simp only [ite_eq_left hj] at hr
        simp only [mem_union,hi,hj,false_or,ite_true]
        constructor
        · intro x a b
          rw [hr.1,hl,hl,hl,prod_add_right]
        · intro x c a
          rw [hr.2,hl,hl,prod_smul_right]
      · simp only [ite_eq_right hi] at hl
        simp only [ite_eq_right hj] at hr
        simp only [mem_union,hi,hj,or_self,ite_false]
        intro x a
        rw [hl,hr]

private theorem mono_eval {F : Type} [Field F] {m : ℕ} {I : Finset (Fin m)}
    {f : Ev F m} (hf : mono I f) :
    (∀ x, tr (f x) = ∏ i ∈ I, tr (x i)) ∧
    (∀ x, (∀ i ∈ I, x i 2=0) → f x 2=0 ∧ f x 1=∏ i ∈ I, x i 1) ∧
    (∀ j : Fin m, f (update (fun _ => P) j S) = if j ∈ I then S else P) ∧
    f (fun _ => P) = P := by
  classical
  apply hf (fun I => { f | (∀ x, tr (f x) = ∏ i ∈ I, tr (x i)) ∧
    (∀ x, (∀ i ∈ I, x i 2=0) → f x 2=0 ∧ f x 1=∏ i ∈ I, x i 1) ∧
    (∀ j : Fin m, f (update (fun _ => P) j S) = if j ∈ I then S else P) ∧
    f (fun _ => P) = P })
  · intro i
    refine ⟨?_,?_,?_,rfl⟩
    · intro x; simp
    · intro x hx; simp at hx; simp [hx]
    · intro j
      by_cases h : j=i
      · subst j; simp
      · simp [h,update_of_ne (Ne.symm h)]
  · intro L T g h hd hg hh
    obtain ⟨hgtr,hgpl,hgon,hgP⟩ := hg
    obtain ⟨hhtr,hhpl,hhon,hhP⟩ := hh
    refine ⟨?_,?_,?_,?_⟩
    · intro x
      rw [tr_prod,hgtr,hhtr,Finset.prod_union hd]
    · intro x hx
      obtain ⟨hg0,hg1⟩ := hgpl x (fun i hi => hx i (mem_union_left T hi))
      obtain ⟨hh0,hh1⟩ := hhpl x (fun i hi => hx i (mem_union_right L hi))
      rw [Finset.prod_union hd,← hg1,← hh1]
      exact prod_plane _ _ hg0 hh0
    · intro j
      dsimp only
      rw [hgon,hhon]
      by_cases hl : j ∈ L
      · have ht : j ∉ T := fun ht => (Finset.disjoint_left.mp hd) hl ht
        simp [hl,ht,SP]
      · by_cases ht : j ∈ T
        · simp [hl,ht,PS]
        · simp [hl,ht,PP]
    · dsimp only
      rw [hgP,hhP,PP]

private def evProps {F : Type} [Field F] {m : ℕ} (f : Ev F m) : Prop :=
  supportLin Finset.univ f ∧
  (∀ x, tr (f x) = (f (fun _ => P) 0) * ∏ i, tr (x i)) ∧
  (∀ x, (∀ i, x i 2=0) → f x 2=0 ∧ f x 1=(f (fun _ => P) 0) * ∏ i, x i 1) ∧
  (∀ j : Fin m, f (update (fun _ => P) j S) = (f (fun _ => P) 0) • S)

private theorem span_props {F : Type} [Field F] {m : ℕ}
    (f : Ev F m) (hf : f ∈ Submodule.span F {g : Ev F m | mono univ g}) :
    evProps f := by
  classical
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨ht,hpl,hs,hP⟩ := mono_eval hg
    refine ⟨mono_support hg,?_,?_,?_⟩
    · intro x; rw [hP,ht]; simp [P]
    · intro x hx
      have h := hpl x (fun i _ => hx i)
      rw [hP]
      simpa [P] using h
    · intro j; rw [hP,hs]; simp [P]
  | zero =>
    refine ⟨?_,?_,?_,?_⟩
    · intro i; simp
    · intro x; simp [tr]
    · intro x hx; simp
    · intro j; simp
  | add g h hg hh hgP hhP =>
    obtain ⟨hgl,hgt,hgpl,hgs⟩ := hgP
    obtain ⟨hhl,hht,hhpl,hhs⟩ := hhP
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      simpa only [mem_univ,ite_true] using
        (show (∀ x a b, (g+h) (update x i (a+b)) = (g+h) (update x i a)+(g+h) (update x i b)) ∧
          (∀ x (c : F) a, (g+h) (update x i (c • a))=c • (g+h) (update x i a)) from by
          have hl := hgl i; have hr := hhl i
          simp only [mem_univ,ite_true] at hl hr
          constructor
          · intro x a b; simp only [Pi.add_apply,hl.1,hr.1]; abel
          · intro x c a; simp only [Pi.add_apply,hl.2,hr.2,smul_add])
    · intro x
      simp only [tr,Pi.add_apply] at *
      rw [add_mul,← hgt,← hht]
      ring
    · intro x hx
      obtain ⟨h0,h1⟩ := hgpl x hx
      obtain ⟨h0',h1'⟩ := hhpl x hx
      simp [h0,h0',h1,h1',add_mul,Pi.add_apply]
    · intro j
      simp [Pi.add_apply,hgs,hhs,add_smul]
  | smul c g hg hgp =>
    obtain ⟨hgl,hgt,hgpl,hgs⟩ := hgp
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      have hl := hgl i
      simp only [mem_univ,ite_true] at hl ⊢
      constructor
      · intro x a b; simp [Pi.smul_apply,hl.1,smul_add]
      · intro x d a; simp [Pi.smul_apply,hl.2,smul_comm c d]
    · intro x
      simp only [tr,Pi.smul_apply,smul_eq_mul] at *
      rw [mul_assoc,← hgt]
      ring
    · intro x hx
      obtain ⟨h0,h1⟩ := hgpl x hx
      simp [Pi.smul_apply,h0,h1,smul_eq_mul,mul_assoc]
    · intro j
      simp [Pi.smul_apply,hgs,smul_smul,smul_eq_mul]

private def toMultilinear {F : Type} [Field F] {m : ℕ} (f : Ev F m)
    (hf : supportLin univ f) : MultilinearMap F (fun _ : Fin m => Pt F) (Pt F) where
  toFun := f
  map_update_add' := by
    intro inst x i a b
    have he : inst = instDecidableEqFin m := Subsingleton.elim _ _
    subst inst
    exact ((ite_eq_left (mem_univ i) ▸ hf i).1 x a b)
  map_update_smul' := by
    intro inst x i c a
    have he : inst = instDecidableEqFin m := Subsingleton.elim _ _
    subst inst
    exact ((ite_eq_left (mem_univ i) ▸ hf i).2 x c a)

private theorem good_tail {F : Type} [Field F] (t : F) (ht : t ≠ 0) (ht1 : t ≠ 1)
    {n : ℕ} (f : MultilinearMap F (fun _ : Fin n => Pt F) (Pt F))
    (hf : f (fun _ => P) 2 ≠ 0) :
    ∃ x : Fin n → Pt F, (∀ i, x i 2 = 0 ∧ x i 1 = 1 ∧ tr (x i) ≠ 0) ∧ f x 2 ≠ 0 := by
  induction n with
  | zero =>
    exact ⟨fun _ => P, fun i => Fin.elim0 i, hf⟩
  | succ n ih =>
    let y : Pt F := ![t-1,1,0]
    have hp : P = (t-1)⁻¹ • (y - R) := by
      ext i
      have ht' : t-1 ≠ 0 := sub_ne_zero.mpr ht1
      fin_cases i <;> simp [P,R,y,Pi.smul_apply,smul_eq_mul,ht']
    have hcons : f.curryLeft P (fun _ => P) 2 ≠ 0 := by
      rw [MultilinearMap.curryLeft_apply]
      convert hf using 2
      funext i
      cases i using Fin.cases <;> rfl
    have he := congrArg (fun z : Pt F => f.curryLeft z) hp
    rw [map_smul, map_sub] at he
    rw [he] at hcons
    have hyR : f.curryLeft y (fun _ => P) 2 ≠ 0 ∨ f.curryLeft R (fun _ => P) 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hcons
      change (t-1)⁻¹ * (f.curryLeft y (fun _ => P) 2 - f.curryLeft R (fun _ => P) 2) = 0
      rw [h.1,h.2,sub_self,mul_zero]
    rcases hyR with hy | hR
    · obtain ⟨x, hx, hn⟩ := ih (f.curryLeft y) hy
      refine ⟨Fin.cons y x, ?_, hn⟩
      intro i
      cases i using Fin.cases
      · simpa [y,tr,sub_add_cancel] using ht
      · exact hx _
    · obtain ⟨x,hx,hn⟩ := ih (f.curryLeft R) hR
      refine ⟨Fin.cons R x, ?_, hn⟩
      intro i
      cases i using Fin.cases
      · simp [R,tr]
      · exact hx _

private theorem point_ext {F : Type} [Field F] (x y : Pt F)
    (htr : tr x = tr y) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x=y := by
  have h0 : x 0=y 0 := by
    unfold tr at htr
    rw [h1,h2] at htr
    exact add_right_cancel (add_right_cancel htr)
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem surj_nonzero {F : Type} [Field F] (t : F) (ht : t ≠ 0) (ht1 : t ≠ 1)
    {n : ℕ} (f : Ev F (n+1)) (hf : evProps f)
    (hc : f (fun _ => P) 0 ≠ 0) : Surjective f := by
  let c := f (fun _ => P) 0
  let fm := toMultilinear f hf.1
  have hon : fm.curryLeft S (fun _ => P) 2 ≠ 0 := by
    change f (Fin.cons S (fun _ => P)) 2 ≠ 0
    have he : Fin.cons (S : Pt F) (fun _ : Fin n => P) =
        update (fun _ : Fin (n+1) => P) 0 S := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he,hf.2.2.2]
    simpa [S] using hc
  obtain ⟨tail,hgood,hn⟩ := good_tail t ht ht1 (fm.curryLeft S) hon
  let L : Pt F →ₗ[F] Pt F := {
    toFun := fun x => fm.curryLeft x tail
    map_add' := fun x y => congrArg (fun g : MultilinearMap F (fun _ : Fin n => Pt F) (Pt F) => g tail) (map_add fm.curryLeft x y)
    map_smul' := fun a x => congrArg (fun g : MultilinearMap F (fun _ : Fin n => Pt F) (Pt F) => g tail) (map_smul fm.curryLeft a x) }
  have heval (x : Pt F) : L x = f (Fin.cons x tail) := rfl
  have hL2 : L S 2 ≠ 0 := hn
  let k := c * ∏ i, tr (tail i)
  have hk : k ≠ 0 := mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ => (hgood i).2.2)
  have htr (x : Pt F) : tr (L x) = k * tr x := by
    rw [heval,hf.2.1,Fin.prod_univ_succ]
    change c * (tr x * ∏ i, tr (tail i)) = k * tr x
    dsimp [k]
    ring
  have hplane (x : Pt F) (hx : x 2=0) : L x 2=0 ∧ L x 1=c*x 1 := by
    rw [heval]
    have h : ∀ i, (Fin.cons x tail : Fin (n+1) → Pt F) i 2=0 := by
      intro i
      cases i using Fin.cases
      · exact hx
      · exact (hgood _).1
    obtain ⟨h0,h1⟩ := hf.2.2.1 _ h
    refine ⟨h0,?_⟩
    rw [h1,Fin.prod_univ_succ]
    have hh : (∏ i : Fin n, tail i 1) = 1 := by
      simp [(fun i => (hgood i).2.1)]
    simp [hh,c]
  intro v
  let q : Pt F := (v 2 / L S 2) • S
  let r := v - L q
  have hr : r 2=0 := by
    dsimp [r,q]
    rw [map_smul]
    change v 2 - (v 2 / L S 2) * L S 2 = 0
    rw [div_mul_cancel₀ _ hL2,sub_self]
  let e : Pt F := ![tr r / k - r 1 / c, r 1 / c,0]
  have he2 : e 2=0 := rfl
  have hetr : tr e = tr r / k := by
    simp [tr,e]
  have hLe : L e = r := by
    apply point_ext
    · rw [htr,hetr,mul_div_cancel₀ _ hk]
    · rw [(hplane e he2).2]
      change c*(r 1/c)=r 1
      rw [mul_div_cancel₀ _ hc]
    · rw [(hplane e he2).1,hr]
  refine ⟨Fin.cons (q+e) tail, ?_⟩
  rw [← heval, map_add,hLe]
  dsimp [r]
  abel

private def traceL {F : Type} [Field F] : Pt F →ₗ[F] F where
  toFun := tr
  map_add' x y := by simp [tr,Pi.add_apply]; ring
  map_smul' c x := by simp [tr,Pi.smul_apply,smul_eq_mul]; ring

private def zeroTraceMap {F : Type} [Field F] {n : ℕ}
    (f : MultilinearMap F (fun _ : Fin n => Pt F) (Pt F))
    (h : ∀ x, tr (f x)=0) :
    MultilinearMap F (fun _ : Fin n => Pt F) (LinearMap.ker (traceL (F := F))) where
  toFun x := ⟨f x,h x⟩
  map_update_add' := by
    intro _ x i a b
    apply Subtype.ext
    exact f.map_update_add x i a b
  map_update_smul' := by
    intro _ x i c a
    apply Subtype.ext
    exact f.map_update_smul x i c a

private def tracePlaneEquiv {F : Type} [Field F] :
    LinearMap.ker (traceL (F := F)) ≃ₗ[F] (Fin 2 → F) where
  toFun x := ![x.val 1,x.val 2]
  invFun x := ⟨![-(x 0+x 1),x 0,x 1], by
    change tr _ = 0
    simp [tr]
    ⟩
  left_inv x := by
    apply Subtype.ext
    apply point_ext
    · have hx : tr x.val = 0 := x.property
      simp [tr]
      dsimp [tr] at hx
      rw [hx]
    · rfl
    · rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl


private theorem common_nonzero {F V E G : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup E] [Module F E] [AddCommGroup G] [Module F G]
    {n : ℕ} (f : MultilinearMap F (fun _ : Fin n => V) E)
    (g : MultilinearMap F (fun _ : Fin n => V) G) (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
  induction n with
  | zero =>
    let x : Fin 0 → V := Fin.elim0
    refine ⟨x, ?_, ?_⟩
    · intro he
      apply hf
      ext y
      rw [Subsingleton.elim y x]
      exact he
    · intro he
      apply hg
      ext y
      rw [Subsingleton.elim y x]
      exact he
  | succ n ih =>
    have hF : ∃ x, f.curryLeft x ≠ 0 := by
      by_contra h
      push Not at h
      apply hf
      ext y
      have he := congrArg (fun k : MultilinearMap F (fun _ : Fin n => V) E => k (Fin.tail y)) (h (y 0))
      simpa using he
    have hG : ∃ x, g.curryLeft x ≠ 0 := by
      by_contra h
      push Not at h
      apply hg
      ext y
      have he := congrArg (fun k : MultilinearMap F (fun _ : Fin n => V) G => k (Fin.tail y)) (h (y 0))
      simpa using he
    obtain ⟨x,hx⟩ := hF
    obtain ⟨y,hy⟩ := hG
    have hz : ∃ z, f.curryLeft z ≠ 0 ∧ g.curryLeft z ≠ 0 := by
      by_cases hgx : g.curryLeft x = 0
      · by_cases hfy : f.curryLeft y = 0
        · exact ⟨x+y, by simpa [hfy] using hx, by simpa [hgx] using hy⟩
        · exact ⟨y,hfy,hy⟩
      · exact ⟨x,hx,hgx⟩
    obtain ⟨z,hzf,hzg⟩ := hz
    obtain ⟨tail,htf,htg⟩ := ih (f.curryLeft z) (g.curryLeft z) hzf hzg
    exact ⟨Fin.cons z tail,htf,htg⟩

private def determinant2 {F : Type} [Field F] (x y : Fin 2 → F) : F :=
  x 0 * y 1 - x 1 * y 0

private theorem dependent2 {F : Type} [Field F] {x y : Fin 2 → F} (hx : x ≠ 0)
    (h : determinant2 x y=0) : ∃ a : F, y = a • x := by
  by_cases h0 : x 0=0
  · have h1 : x 1 ≠ 0 := by
      intro hz
      apply hx
      ext i
      fin_cases i <;> assumption
    have hy0 : y 0=0 := by
      dsimp [determinant2] at h
      rw [h0,zero_mul,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨y 1/x 1,?_⟩
    ext i
    fin_cases i
    · simp [hy0,h0]
    · simp [Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h1]
  · refine ⟨y 0/x 0,?_⟩
    ext i
    fin_cases i
    · simp [Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ h0]
    · change y 1 = y 0 / x 0 * x 1
      field_simp
      dsimp [determinant2] at h
      linear_combination h

private theorem combination2 {F : Type} [Field F] {x y : Fin 2 → F}
    (h : determinant2 x y ≠ 0) (z : Fin 2 → F) :
    ∃ a b : F, a • x + b • y = z := by
  refine ⟨determinant2 z y / determinant2 x y, determinant2 x z / determinant2 x y,?_⟩
  ext i
  fin_cases i
  · change determinant2 z y / determinant2 x y * x 0 + determinant2 x z / determinant2 x y * y 0 = z 0
    field_simp
    unfold determinant2
    ring
  · change determinant2 z y / determinant2 x y * x 1 + determinant2 x z / determinant2 x y * y 1 = z 1
    field_simp
    unfold determinant2
    ring

private theorem multilinear_two_dim_range {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 0 < n) (f : MultilinearMap F (fun _ : Fin n => V) (Fin 2 → F)) :
    ∃ W : Submodule F (Fin 2 → F), Set.range f = (W : Set (Fin 2 → F)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hsurj : Function.Surjective f
    · exact ⟨⊤, by ext y; simp [hsurj y]⟩
    let X := Set.range f
    have hzero : (0 : Fin 2 → F) ∈ X := ⟨0, f.map_zero⟩
    have hsmul (a : F) (y : Fin 2 → F) (hy : y ∈ X) : a • y ∈ X := by
      obtain ⟨x,rfl⟩ := hy
      refine ⟨Function.update x 0 (a • x 0),?_⟩
      simp [f.map_update_smul]
    have hadd (y z : Fin 2 → F) (hy : y ∈ X) (hz : z ∈ X) : y+z ∈ X := by
      by_cases hy0 : y=0
      · simpa [hy0] using hz
      by_cases hd : determinant2 y z = 0
      · obtain ⟨a,rfl⟩ := dependent2 hy0 hd
        have he : y + a • y = (1+a) • y := by rw [add_smul,one_smul]
        rw [he]
        exact hsmul _ _ hy
      exfalso
      apply hsurj
      obtain ⟨u,hu⟩ := hy
      obtain ⟨v,hv⟩ := hz
      let g := f.curryLeft (u 0)
      let h := f.curryLeft (v 0)
      have hgy : g (Fin.tail u) = y := by simpa [g] using hu
      have hhz : h (Fin.tail v) = z := by simpa [h] using hv
      have hz0 : z ≠ 0 := by
        intro hzz
        exact hd (by simp [hzz,determinant2])
      have hg_nonzero : g ≠ 0 := by
        intro he
        rw [he] at hgy
        exact hy0 hgy.symm
      have hh_nonzero : h ≠ 0 := by
        intro he
        rw [he] at hhz
        exact hz0 hhz.symm
      have hline (q : MultilinearMap F (fun _ : Fin n => V) (Fin 2 → F)) (w : Fin 2 → F)
          (hw : w ≠ 0) (hx : w ∈ Set.range q) (hsub : Set.range q ⊆ X) :
          ∀ tail, ∃ a : F, q tail = a • w := by
        intro tail
        apply dependent2 hw
        by_cases hdet : determinant2 w (q tail)=0
        · exact hdet
        exfalso
        apply hsurj
        cases n with
        | zero =>
          obtain ⟨s,hs⟩ := hx
          have he : s=tail := Subsingleton.elim _ _
          rw [he] at hs
          exact False.elim (hdet (by simp [hs,determinant2,mul_comm]))
        | succ n =>
          obtain ⟨W,hW⟩ := ih (by omega) q
          have hwW : w ∈ W := by rw [← SetLike.mem_coe,← hW]; exact hx
          have hqW : q tail ∈ W := by rw [← SetLike.mem_coe,← hW]; exact ⟨tail,rfl⟩
          intro t
          obtain ⟨a,b,hab⟩ := combination2 hdet t
          have ht : t ∈ W := hab ▸ W.add_mem (W.smul_mem a hwW) (W.smul_mem b hqW)
          apply hsub
          rw [hW]
          exact ht
      have hgs : Set.range g ⊆ X := by
        rintro w ⟨tail,rfl⟩
        exact ⟨Fin.cons (u 0) tail,rfl⟩
      have hhs : Set.range h ⊆ X := by
        rintro w ⟨tail,rfl⟩
        exact ⟨Fin.cons (v 0) tail,rfl⟩
      obtain ⟨tail,htg,hth⟩ := common_nonzero g h hg_nonzero hh_nonzero
      obtain ⟨a,ha⟩ := hline g y hy0 ⟨_,hgy⟩ hgs tail
      obtain ⟨b,hb⟩ := hline h z hz0 ⟨_,hhz⟩ hhs tail
      have ha0 : a ≠ 0 := by intro ha0; apply htg; simp [ha,ha0]
      have hb0 : b ≠ 0 := by intro hb0; apply hth; simp [hb,hb0]
      have hd' : determinant2 (g tail) (h tail) ≠ 0 := by
        rw [ha,hb]
        have he : determinant2 (a • y) (b • z) = (a*b)*determinant2 y z := by
          simp [determinant2,Pi.smul_apply,smul_eq_mul]
          ring
        rw [he]
        exact mul_ne_zero (mul_ne_zero ha0 hb0) hd
      intro t
      obtain ⟨c,d,hcd⟩ := combination2 hd' t
      refine ⟨Fin.cons (c • u 0 + d • v 0) tail,?_⟩
      rw [← MultilinearMap.curryLeft_apply, map_add, map_smul,map_smul]
      exact hcd
    exact ⟨{carrier := X, zero_mem' := hzero, add_mem' := hadd _ _, smul_mem' := hsmul},rfl⟩

private theorem zero_sum_range {F : Type} [Field F] {n : ℕ} (hn : 0<n)
    (f : Ev F n) (hf : evProps f) (hc : f (fun _ => P) 0 = 0) :
    ∃ W : Submodule F (Pt F), Set.range f = (W : Set (Pt F)) := by
  let fm := toMultilinear f hf.1
  have ht : ∀ x, tr (fm x)=0 := by
    intro x
    change tr (f x)=0
    rw [hf.2.1,hc,zero_mul]
  let z := zeroTraceMap fm ht
  let e := tracePlaneEquiv (F := F)
  let g := e.toLinearMap.compMultilinearMap z
  obtain ⟨W,hW⟩ := multilinear_two_dim_range hn g
  let j : (Fin 2 → F) →ₗ[F] Pt F := (LinearMap.ker (traceL (F := F))).subtype.comp e.symm.toLinearMap
  have hj (x : Fin n → Pt F) : j (g x) = f x := by
    change (e.symm (e (z x))).val = f x
    rw [e.symm_apply_apply]
    rfl
  refine ⟨W.map j,?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨g x, ?_,hj x⟩
    rw [← hW]
    exact ⟨x,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    have hu' : u ∈ Set.range g := by rw [hW]; exact hu
    obtain ⟨x,rfl⟩ := hu'
    exact ⟨x,(hj x).symm⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro F inst _ hω m hm
  dsimp
  intro p hp
  have hprop : evProps p := span_props p hp
  by_cases hc : p (fun _ => P) 0 = 0
  · exact zero_sum_range hm p hprop hc
  · obtain ⟨ω,hω3,hω1⟩ := hω
    have hω0 : ω ≠ 0 := by intro h; simp [h] at hω3
    cases m with
    | zero => omega
    | succ n =>
      have hp' := surj_nonzero ω hω0 hω1 p hprop hc
      exact ⟨⊤, by ext y; simp [hp' y]⟩
