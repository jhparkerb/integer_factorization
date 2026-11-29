import IntegerFactorization.Sec6.CharSampler

/-!
# Time and space of the `𝔽_ℓ[X]` routines (Lemma 5.1(3), PDF pp. 41–42)

Lemma 5.1(3) (PDF p. 41): "Sampling `L_ch` … i.i.d. uniform elements … takes expected bit
operations `≤ L_N(1/3, 7)` and deterministic space `≤ L_N(1/3, 4)`." The paper states no cost for
any `𝔽_ℓ[X]` step (paper silent, `docs/plans/costs.md` §C): each routine of `FlPolyComp` performs
its coefficient arithmetic by the §2.1 integer primitives (PDF p. 7: "Addition, multiplication,
division with remainder, and extended Euclidean gcd on `n`-bit integers run deterministically in
`O(n²)` bit operations and `O(n)` space"). This file bounds the composed charges, on every coin
sequence, for the count of p. 42: polynomials of degree `< n` over `𝔽_ℓ` (lists of length `≤ n`
with entries in `{0, …, ℓ−1}`), every primitive call on integers of at most `κ = 2 C lg ℓ` bits,
so one call costs at most `U = C κ²` bit operations and `W = C κ` space (`uT`, `uS`).

* `Comp.Bnd c t s Q`: on every coin sequence `c` halts within time `t` and space `s` with a result
  satisfying `Q`; `Comp.Bnd.bind`, `Comp.bnd_iterate` (the overwrite loop: time adds, space is
  the maximum over the passes of state + pass).
* The bounds (`n ≥ 1`): sum, difference `O(n) U`; product `O(n²) U`; long division and remainder
  `O(n²) U`; gcd `O(n³) U`; `bᵉ mod g` `O(n² lg e) U`; derivative `O(n) U`; `∏(X − sₘ)` over
  `k` roots `O(k³) U`; every routine in space `O(n) W` (`O(k) W` for the product of linear
  factors).
-/

namespace IntegerFactorization

open Polynomial
open scoped _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-- On every coin sequence `c` halts within time `t` and space `s`, with a result satisfying
`Q`. -/
def Bnd (c : Comp α) (t s : ℕ) (Q : α → Prop) : Prop :=
  ∀ ω, ∃ x k, c ω = some (x, k) ∧ Q x ∧ k.time ≤ t ∧ k.space ≤ s

theorem bnd_pure {a : α} {Q : α → Prop} (h : Q a) : (Comp.pure a).Bnd 0 0 Q :=
  fun _ => ⟨a, ⟨0, 0⟩, rfl, h, by simp, by simp⟩

theorem Bnd.mono {c : Comp α} {t s t' s' : ℕ} {Q Q' : α → Prop} (h : c.Bnd t s Q) (ht : t ≤ t')
    (hs : s ≤ s') (hQ : ∀ x, Q x → Q' x) : c.Bnd t' s' Q' := fun ω => by
  obtain ⟨x, k, h1, h2, h3, h4⟩ := h ω
  exact ⟨x, k, h1, hQ x h2, h3.trans (by exact_mod_cast ht), h4.trans (by exact_mod_cast hs)⟩

theorem Bnd.bind [Sized α] {c : Comp α} {f : α → Comp β} {t₁ s₁ t₂ s₂ b : ℕ} {Q : α → Prop}
    {R : β → Prop} (hc : c.Bnd t₁ s₁ Q) (hf : ∀ x, Q x → Sized.bits x ≤ b ∧ (f x).Bnd t₂ s₂ R) :
    (c >>=ᶜ f).Bnd (t₁ + t₂) (max s₁ (b + s₂)) R := fun ω => by
  obtain ⟨x, k, h1, h2, h3, h4⟩ := hc (evens ω)
  obtain ⟨hb, hf'⟩ := hf x h2
  obtain ⟨y, k', g1, g2, g3, g4⟩ := hf' (odds ω)
  refine ⟨y, ⟨k.time + k'.time, max k.space (Sized.bits x + k'.space)⟩, ?_, g2, ?_, ?_⟩
  · simp [Comp.bind, h1, g1]
  · push_cast; exact add_le_add h3 g3
  · push_cast; exact max_le_max h4 (add_le_add (Nat.cast_le.2 hb) g4)

/-- A deterministic computation's bound also pins its value. -/
theorem Bnd.det {c : Comp α} {t s : ℕ} {Q : α → Prop} {v : α} (h : c.Bnd t s Q)
    (hv : c.DetVal v) : c.Bnd t s (fun x => x = v ∧ Q x) := fun ω => by
  obtain ⟨x, k, h1, h2, h3, h4⟩ := h ω
  obtain ⟨k', hk'⟩ := hv
  have := (Prod.ext_iff.1 (Option.some.inj (h1.symm.trans (hk' ω)))).1
  exact ⟨x, k, h1, ⟨this, h2⟩, h3, h4⟩

theorem Bnd.time_le {c : Comp α} {t s : ℕ} {Q : α → Prop} (h : c.Bnd t s Q) (ω : ℕ → Bool) :
    c.time ω ≤ t := by
  obtain ⟨x, k, h1, -, h3, -⟩ := h ω
  simp only [time, h1, Option.elim_some]; exact h3

theorem Bnd.space_le {c : Comp α} {t s : ℕ} {Q : α → Prop} (h : c.Bnd t s Q) (ω : ℕ → Bool) :
    c.space ω ≤ s := by
  obtain ⟨x, k, h1, -, -, h4⟩ := h ω
  simp only [space, h1, Option.elim_some]; exact h4

theorem Bnd.out {c : Comp α} {t s : ℕ} {Q : α → Prop} (h : c.Bnd t s Q) (ω : ℕ → Bool) (x : α)
    (hx : c.out ω = some x) : Q x := by
  obtain ⟨y, k, h1, h2, -, -⟩ := h ω
  simp only [Comp.out, h1, Option.map_some, Option.some.injEq] at hx
  exact hx ▸ h2

theorem Bnd.expTime_le {c : Comp α} {t s : ℕ} {Q : α → Prop} (h : c.Bnd t s Q) :
    c.expTime ≤ ((t : ℕ∞) : ENNReal) :=
  expTime_le_of_time_le h.time_le

/-- **The overwrite loop's bound** (`Comp.iterate`, PDF p. 8 "by overwriting `u`"): if every pass
`x` (with `ok x`) from a state `s` satisfying `Inv zs s` (`zs` the entries already processed, most
recent first, fewer than `N`) runs in time `T x` and space `sp` with `bits s + sp ≤ S`, and its
result satisfies `Inv (x :: zs)`, then the loop runs in time `∑ T x` and space `S`. -/
theorem bnd_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (ok : γ → Prop)
    (Inv : List γ → σ → Prop) (T : γ → ℕ) (S N : ℕ)
    (h : ∀ zs x s, ok x → zs.length < N → Inv zs s →
      ∃ sp, Sized.bits s + sp ≤ S ∧ (step x s).Bnd (T x) sp (Inv (x :: zs))) :
    ∀ (xs zs : List γ) (s : σ), (∀ x ∈ xs, ok x) → zs.length + xs.length ≤ N → Inv zs s →
      (iterate step xs s).Bnd (xs.map T).sum S (Inv (xs.reverse ++ zs))
  | [], zs, s, _, _, hI => by
    rw [iterate_nil]
    exact (bnd_pure (Q := Inv ([].reverse ++ zs)) (by simpa using hI)).mono (by simp)
      (Nat.zero_le _) fun _ h => h
  | x :: xs, zs, s, hok, hlen, hI => fun ω => by
    simp only [List.length_cons] at hlen
    obtain ⟨sp, hsp, hb⟩ := h zs x s (hok x (by simp)) (by omega) hI
    obtain ⟨s', k, h1, h2, h3, h4⟩ := hb (evens ω)
    obtain ⟨y, k', g1, g2, g3, g4⟩ := bnd_iterate ok Inv T S N h xs (x :: zs) s'
      (fun y hy => hok y (by simp [hy])) (by simp only [List.length_cons]; omega) h2 (odds ω)
    refine ⟨y, ⟨k.time + k'.time, max (Sized.bits s + k.space) k'.space⟩, ?_, ?_, ?_, ?_⟩
    · simp [iterate_cons, seqWith_eq, seqRest, h1, g1, overCost]
    · simpa using g2
    · simp only [List.map_cons, List.sum_cons]; rw [Nat.cast_add]; exact add_le_add h3 g3
    · refine max_le ?_ g4
      calc (Sized.bits s : ℕ∞) + k.space ≤ Sized.bits s + sp := add_le_add le_rfl h4
        _ ≤ S := by exact_mod_cast hsp

end Comp

theorem DetCost.bnd_run {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) :
    k.run.Bnd t s (· = v) :=
  fun _ => ⟨v, ⟨k.time, k.space⟩, rfl, rfl, by show (k.time : ℕ∞) ≤ t; exact_mod_cast k.time_le,
    by show (k.space : ℕ∞) ≤ s; exact_mod_cast k.space_le⟩

/-! ### Units of cost -/

namespace Primitives

open FlPoly

variable (prim : Primitives)

/-- The constant of §2.1 is at least `1` (the addition primitive writes its result `0`, one bit,
within space `C`). -/
theorem one_le_C : 1 ≤ prim.C := by
  have h := (prim.add 0 0).fits
  simpa [Sized.bits, ilg, lg] using h

variable (p : ℕ)

/-- The bit bound `κ = 2 C lg ℓ` of every integer the `𝔽_ℓ[X]` routines pass to a primitive. -/
def kap : ℕ := 2 * prim.C * lg p

/-- The time `U = C κ²` of one primitive call on integers of `≤ κ` bits. -/
def uT : ℕ := prim.C * prim.kap p ^ 2

/-- The space `W = C κ` of one primitive call on integers of `≤ κ` bits. -/
def uS : ℕ := prim.C * prim.kap p

theorem lg_le_kap : lg p ≤ prim.kap p := by
  have := prim.one_le_C
  unfold kap
  nlinarith [le_max_left 1 p.size]

theorem one_le_lg (n : ℕ) : 1 ≤ lg n := le_max_left _ _

theorem one_le_uS : 1 ≤ prim.uS p := by
  have h1 := prim.one_le_C
  have h2 := prim.lg_le_kap p
  have h3 := one_le_lg p
  unfold uS; nlinarith

theorem kap_le_uS : prim.kap p ≤ prim.uS p := by
  have h1 := prim.one_le_C
  unfold uS; nlinarith

/-- A primitive on two integers of `≤ κ` bits costs `≤ U` time and `≤ W` space. -/
theorem prim_le {x y : ℕ} (hx : x ≤ prim.kap p) (hy : y ≤ prim.kap p) :
    prim.C * max x y ^ 2 ≤ prim.uT p ∧ prim.C * max x y ≤ prim.uS p := by
  have hm : max x y ≤ prim.kap p := max_le hx hy
  exact ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2), Nat.mul_le_mul_left _ hm⟩

theorem ilg_le_kap {a : ℤ} (ha : a.natAbs ≤ p ^ 2) : ilg a ≤ prim.kap p := by
  have h1 : ilg a ≤ 2 * lg p := (lg_mono ha).trans (lg_sq_le p)
  have h2 := prim.one_le_C
  unfold kap
  nlinarith

theorem natAbs_sq_of {a : ℤ} (ha : a.natAbs ≤ p) : a.natAbs ≤ p ^ 2 :=
  ha.trans (Nat.le_self_pow (by norm_num) p)

/-- An entry `|a| ≤ ℓ` is stored in `≤ W` bits. -/
theorem bits_ent_le {a : ℤ} (ha : a.natAbs ≤ p) : Sized.bits a ≤ prim.uS p := by
  have h1 : a.natAbs.size ≤ lg p := (Nat.size_le_size ha).trans (le_max_right _ _)
  have h2 := one_le_lg p
  have h3 := prim.lg_le_kap p
  have h4 := prim.kap_le_uS p
  have h5 : 2 * lg p ≤ prim.kap p := by unfold kap; nlinarith [prim.one_le_C]
  show a.natAbs.size + 1 ≤ prim.uS p
  omega

/-- A list of entries `|a| ≤ ℓ` is stored in `≤ (length + 1) W` bits. -/
theorem bits_list_le {l : List ℤ} (hl : ∀ a ∈ l, a.natAbs ≤ p) :
    Sized.bits l ≤ (l.length + 1) * prim.uS p := by
  show (l.map Sized.bits).sum + 1 ≤ _
  have h : (l.map Sized.bits).sum ≤ l.length * prim.uS p := by
    have := List.sum_le_length_nsmul (l.map Sized.bits) (prim.uS p) (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact prim.bits_ent_le p (hl a ha))
    simpa using this
  have := prim.one_le_uS p
  nlinarith

variable {p}

theorem natAbs_le_of_red {l : List ℤ} (hl : Red p l) : ∀ a ∈ l, a.natAbs ≤ p := fun a ha => by
  have := hl a ha; omega

theorem bits_red_le {l : List ℤ} (hl : Red p l) {m : ℕ} (hm : l.length ≤ m) :
    Sized.bits l ≤ (m + 1) * prim.uS p :=
  (prim.bits_list_le p (natAbs_le_of_red hl)).trans (Nat.mul_le_mul_right _ (by omega))

/-- An entry of `𝔽_ℓ` (`0 ≤ a < ℓ`). -/
def Ent (p : ℕ) (a : ℤ) : Prop := 0 ≤ a ∧ a < p

theorem Ent.natAbs_le {a : ℤ} (h : Ent p a) : a.natAbs ≤ p := by
  unfold Ent at h; omega

/-- `Red` lists in the `Bnd` form: entries in `𝔽_ℓ`, length `≤ n`. -/
def RL (p n : ℕ) (l : List ℤ) : Prop := Red p l ∧ l.length ≤ n

theorem red_append {a b : List ℤ} (ha : Red p a) (hb : Red p b) : Red p (a ++ b) :=
  fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)

theorem red_drop {a : List ℤ} (ha : Red p a) (k : ℕ) : Red p (a.drop k) :=
  fun x hx => ha x (List.mem_of_mem_drop hx)

/-- A §2.1 primitive on integers of `≤ κ` bits: time `≤ U`, space `≤ W`, result in `≤ W` bits. -/
theorem bnd_prim {α : Type} [Sized α] {v : α} {a b : ℤ}
    (k : DetCost v (prim.C * max (ilg a) (ilg b) ^ 2) (prim.C * max (ilg a) (ilg b)))
    (ha : ilg a ≤ prim.kap p) (hb : ilg b ≤ prim.kap p) :
    k.run.Bnd (prim.uT p) (prim.uS p) (· = v) ∧ Sized.bits v ≤ prim.uS p := by
  have h := prim.prim_le p ha hb
  exact ⟨(DetCost.bnd_run k).mono h.1 h.2 fun _ h => h, k.fits.trans h.2⟩

variable [Fact p.Prime]

/-! ### Coefficient arithmetic -/

/-- `a mod ℓ` (one §2.1 division) for `a` of `≤ A` bits: time `≤ C A²`, space `≤ C A`. -/
theorem bnd_modPC_gen (a : ℤ) {A : ℕ} (ha : ilg a ≤ A) (hp : lg p ≤ A) :
    (prim.modPC p a).Bnd (prim.C * A ^ 2) (prim.C * A) (Ent p) := by
  have hm : max (ilg a) (ilg (p : ℤ)) ≤ A := max_le ha (by rw [ilg_natCast]; exact hp)
  have hf := (prim.divmod a p (natCast_ne_zero p)).fits
  unfold modPC
  refine ((DetCost.bnd_run _).bind (b := prim.C * A) (t₂ := 0) (s₂ := 0) (R := Ent p)
    fun x hx => ⟨?_, ?_⟩).mono ?_ ?_ fun _ h => h
  · rw [hx]; exact hf.trans (Nat.mul_le_mul_left _ hm)
  · rw [hx]; exact Comp.bnd_pure (emod_red a)
  · simpa using Nat.mul_le_mul_left prim.C (Nat.pow_le_pow_left hm 2)
  · exact max_le (Nat.mul_le_mul_left _ hm) (by simp)

theorem bnd_modPC (a : ℤ) (ha : ilg a ≤ prim.kap p) :
    (prim.modPC p a).Bnd (prim.uT p) (prim.uS p) (Ent p) :=
  prim.bnd_modPC_gen a ha (prim.lg_le_kap p)

theorem two_le_p : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem bnd_addModC {x y : ℤ} (hx : Ent p x) (hy : Ent p y) :
    (prim.addModC p x y).Bnd (2 * prim.uT p) (2 * prim.uS p) (Ent p) := by
  have h2 := two_le_p (p := p)
  have hxy : (x + y).natAbs ≤ p ^ 2 := by
    unfold Ent at hx hy
    have : (x + y).natAbs ≤ 2 * p := by omega
    nlinarith
  obtain ⟨h1, hb⟩ := prim.bnd_prim (prim.add x y)
    (prim.ilg_le_kap p (natAbs_sq_of p hx.natAbs_le))
    (prim.ilg_le_kap p (natAbs_sq_of p hy.natAbs_le))
  refine (h1.bind fun z hz => ⟨by subst hz; exact hb,
    by subst hz; exact prim.bnd_modPC _ (prim.ilg_le_kap p hxy)⟩).mono (by omega) (by omega)
    fun _ h => h

theorem bnd_mulModC {x y : ℤ} (hx : x.natAbs ≤ p) (hy : y.natAbs ≤ p) :
    (prim.mulModC p x y).Bnd (2 * prim.uT p) (2 * prim.uS p) (Ent p) := by
  have hxy : (x * y).natAbs ≤ p ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hx hy
  obtain ⟨h1, hb⟩ := prim.bnd_prim (prim.mul x y)
    (prim.ilg_le_kap p (natAbs_sq_of p hx)) (prim.ilg_le_kap p (natAbs_sq_of p hy))
  refine (h1.bind fun z hz => ⟨by subst hz; exact hb,
    by subst hz; exact prim.bnd_modPC _ (prim.ilg_le_kap p hxy)⟩).mono (by omega) (by omega)
    fun _ h => h

theorem bnd_negModC {y : ℤ} (hy : y.natAbs ≤ p) :
    (prim.negModC p y).Bnd (prim.uT p) (prim.uS p) (Ent p) :=
  prim.bnd_modPC _ (prim.ilg_le_kap p (natAbs_sq_of p (by simpa using hy)))

/-! ### Loops over coefficient lists -/

omit [Fact p.Prime] in
/-- `flMapC f l`: `|l|` calls of `f`, the results overwriting the state. -/
theorem bnd_flMapC {f : ℤ → Comp ℤ} {tf sf : ℕ} (hsf : prim.uS p ≤ sf) (l : List ℤ)
    (hf : ∀ a ∈ l, (f a).Bnd tf sf (Ent p)) :
    (flMapC f l).Bnd (l.length * tf) ((l.length + 1) * prim.uS p + sf)
      (fun r => Red p r ∧ r.length = l.length) := by
  have hpass : ∀ (zs : List ℤ) (x : ℤ) (acc : List ℤ), (f x).Bnd tf sf (Ent p) →
      zs.length < l.length → (Red p acc ∧ acc.length = zs.length) →
      ∃ sp, Sized.bits acc + sp ≤ (l.length + 1) * prim.uS p + sf ∧
        (Comp.pushPass f x acc).Bnd tf sp
          (fun r => Red p r ∧ r.length = (x :: zs).length) := by
    intro zs x acc hx hz hI
    refine ⟨sf, ?_, ?_⟩
    · have := prim.bits_red_le hI.1 (m := l.length) (by omega)
      omega
    · unfold Comp.pushPass
      refine (hx.bind fun y hy => ⟨prim.bits_ent_le p hy.natAbs_le,
        Comp.bnd_pure ⟨red_append hI.1 (fun z hz => by simp at hz; rw [hz]; exact hy),
          by simp [hI.2]⟩⟩).mono (by simp) (by omega) fun _ h => h
  unfold flMapC
  refine (Comp.bnd_iterate (fun a => (f a).Bnd tf sf (Ent p))
    (fun zs acc => Red p acc ∧ acc.length = zs.length) (fun _ => tf) _ l.length
    hpass l [] [] hf (by simp) ⟨red_nil, rfl⟩).mono (by simp) le_rfl
    fun r h => ⟨h.1, by simpa using h.2⟩

omit [Fact p.Prime] in
/-- `flZipC f a b`: `min(|a|, |b|)` calls of `f`, then the longer list's tail appended. -/
theorem bnd_flZipC {f : ℤ → ℤ → Comp ℤ} {tf sf : ℕ} (hsf : prim.uS p ≤ sf) {a b : List ℤ}
    (ha : Red p a) (hb : Red p b) (hf : ∀ x y, Ent p x → Ent p y → (f x y).Bnd tf sf (Ent p))
    {n : ℕ} (hn : a.length ≤ n ∧ b.length ≤ n) :
    (flZipC f a b).Bnd (n * tf) ((n + 1) * prim.uS p + sf)
      (fun r => Red p r ∧ r.length = max a.length b.length) := by
  have hz : (a.zip b).length ≤ n := by rw [List.length_zip]; omega
  have hpass : ∀ (zs : List (ℤ × ℤ)) (x : ℤ × ℤ) (acc : List ℤ), (Ent p x.1 ∧ Ent p x.2) →
      zs.length < (a.zip b).length → (Red p acc ∧ acc.length = zs.length) →
      ∃ sp, Sized.bits acc + sp ≤ (n + 1) * prim.uS p + sf ∧
        (Comp.pushPass (fun xy : ℤ × ℤ => f xy.1 xy.2) x acc).Bnd tf sp
          (fun r => Red p r ∧ r.length = (x :: zs).length) := by
    intro zs x acc hx hzs hI
    refine ⟨sf, ?_, ?_⟩
    · have := prim.bits_red_le hI.1 (m := n) (by omega)
      omega
    · unfold Comp.pushPass
      refine ((hf _ _ hx.1 hx.2).bind fun y hy => ⟨prim.bits_ent_le p hy.natAbs_le,
        Comp.bnd_pure ⟨red_append hI.1 (fun z hz => by simp at hz; rw [hz]; exact hy),
          by simp [hI.2]⟩⟩).mono (by simp) (by omega) fun _ h => h
  have hloop := Comp.bnd_iterate (fun x : ℤ × ℤ => Ent p x.1 ∧ Ent p x.2)
    (fun zs acc => Red p acc ∧ acc.length = zs.length) (fun _ => tf) _ (a.zip b).length
    hpass (a.zip b) [] [] (fun x hx => ⟨ha _ (List.of_mem_zip hx).1, hb _ (List.of_mem_zip hx).2⟩)
    (by simp) ⟨red_nil, rfl⟩
  unfold flZipC
  refine (hloop.bind (b := (n + 1) * prim.uS p) (t₂ := 0) (s₂ := 0) fun r hr => ⟨?_, ?_⟩).mono
    ?_ ?_ fun _ h => h
  · simp only [List.append_nil, List.length_reverse] at hr
    exact prim.bits_red_le hr.1 (by rw [hr.2, List.length_zip]; omega)
  · simp only [List.append_nil, List.length_reverse] at hr
    refine Comp.bnd_pure ⟨red_append (red_append hr.1 (red_drop ha _)) (red_drop hb _), ?_⟩
    simp only [List.length_append, List.length_drop, hr.2, List.length_zip]
    omega
  · simp only [List.map_const', List.sum_replicate, smul_eq_mul, add_zero]
    exact Nat.mul_le_mul_right _ hz
  · have := prim.one_le_uS p
    simp only [add_zero]
    exact max_le le_rfl (by nlinarith)

omit [Fact p.Prime] in
theorem bnd_flNormC {l : List ℤ} (hl : Red p l) :
    (flNormC l).Bnd 0 0 (fun r => Red p r ∧ r.length ≤ l.length) :=
  Comp.bnd_pure ⟨red_normV hl, length_normV_le l⟩

/-! ### Sum, difference, scalar multiple -/

theorem bnd_flAddRawC {a b : List ℤ} (ha : Red p a) (hb : Red p b) {n : ℕ}
    (hn : a.length ≤ n ∧ b.length ≤ n) :
    (prim.flAddRawC p a b).Bnd (n * (2 * prim.uT p)) ((n + 3) * prim.uS p)
      (fun r => Red p r ∧ r.length = max a.length b.length) :=
  (prim.bnd_flZipC (by omega) ha hb (fun _ _ hx hy => prim.bnd_addModC hx hy) hn).mono le_rfl
    (by nlinarith) fun _ h => h

theorem bnd_flNegRawC {b : List ℤ} (hb : Red p b) :
    (prim.flNegRawC p b).Bnd (b.length * prim.uT p) ((b.length + 2) * prim.uS p)
      (fun r => Red p r ∧ r.length = b.length) :=
  (prim.bnd_flMapC le_rfl b fun a ha => prim.bnd_negModC (natAbs_le_of_red hb a ha)).mono le_rfl
    (by nlinarith) fun _ h => h

theorem bnd_flSmulRawC {c : ℤ} (hc : c.natAbs ≤ p) {b : List ℤ} (hb : Red p b) :
    (prim.flSmulRawC p c b).Bnd (b.length * (2 * prim.uT p)) ((b.length + 3) * prim.uS p)
      (fun r => Red p r ∧ r.length = b.length) :=
  (prim.bnd_flMapC (by omega) b fun a ha =>
    prim.bnd_mulModC hc (natAbs_le_of_red hb a ha)).mono le_rfl (by nlinarith) fun _ h => h

theorem bnd_flSubRawC {a b : List ℤ} (ha : Red p a) (hb : Red p b) {n : ℕ}
    (hn : a.length ≤ n ∧ b.length ≤ n) :
    (prim.flSubRawC p a b).Bnd (3 * n * prim.uT p) ((2 * n + 4) * prim.uS p)
      (fun r => Red p r ∧ r.length = max a.length b.length) := by
  unfold flSubRawC
  refine ((prim.bnd_flNegRawC hb).bind (b := (n + 1) * prim.uS p) fun nb hnb =>
    ⟨prim.bits_red_le hnb.1 (by omega), (prim.bnd_flAddRawC ha hnb.1 (n := n)
      (by omega)).mono le_rfl le_rfl fun r h => ⟨h.1, by rw [h.2, hnb.2]⟩⟩).mono ?_ ?_
    fun _ h => h
  · have := Nat.mul_le_mul_right (prim.uT p) hn.2
    nlinarith
  · have := Nat.mul_le_mul_right (prim.uS p) hn.2
    exact max_le (by nlinarith) (by nlinarith)

/-- **Difference** in `𝔽_ℓ[X]`: time `≤ 3 n U`, space `≤ (2n + 4) W`. -/
theorem bnd_flSubC {a b : List ℤ} (ha : Red p a) (hb : Red p b) {n : ℕ}
    (hn : a.length ≤ n ∧ b.length ≤ n) :
    (prim.flSubC p a b).Bnd (3 * n * prim.uT p) ((2 * n + 4) * prim.uS p) (RL p n) := by
  unfold flSubC
  refine ((prim.bnd_flSubRawC ha hb hn).bind (b := (n + 1) * prim.uS p) fun r hr =>
    ⟨prim.bits_red_le hr.1 (by omega), (bnd_flNormC hr.1).mono le_rfl le_rfl
      fun x h => ⟨h.1, by omega⟩⟩).mono (by simp) ?_ fun _ h => h
  exact max_le le_rfl (by nlinarith)


/-! ### Product -/

omit [Fact p.Prime] in
theorem ent_getLastD {l : List ℤ} (hl : Red p l) (hp : 0 < p) : Ent p (l.getLastD 0) := by
  rcases l.eq_nil_or_concat with rfl | ⟨l', a, rfl⟩
  · show (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < p
    exact ⟨le_rfl, by exact_mod_cast hp⟩
  · have : (l'.concat a).getLastD 0 = a := by simp
    rw [this]; exact hl a (by simp)

theorem red_cons_zero {r : List ℤ} (hr : Red p r) : Red p (0 :: r) :=
  red_cons.2 ⟨⟨le_rfl, by have := one_lt_p (p := p); omega⟩, hr⟩

/-- One pass of the schoolbook product: time `≤ (2n + 2(m+1)) U`, space `≤ (n + m + 5) W`. -/
theorem bnd_flMulRawPass {b : List ℤ} (hb : Red p b) {n m : ℕ} (hbn : b.length ≤ n)
    (hnm : n ≤ m + 1) {x : ℤ} (hx : Ent p x) {r : List ℤ} (hr : Red p r) (hrm : r.length ≤ m) :
    (prim.flMulRawPass p b x r).Bnd (n * (2 * prim.uT p) + (m + 1) * (2 * prim.uT p))
      ((n + m + 5) * prim.uS p)
      (fun r' => Red p r' ∧ r'.length = max b.length (r.length + 1)) := by
  unfold flMulRawPass
  refine ((prim.bnd_flSmulRawC hx.natAbs_le hb).bind (b := (n + 1) * prim.uS p)
    (t₂ := (m + 1) * (2 * prim.uT p)) (s₂ := (m + 4) * prim.uS p) fun xb hxb =>
    ⟨prim.bits_red_le hxb.1 (by omega), (prim.bnd_flAddRawC hxb.1 (red_cons_zero hr)
      (n := m + 1) (by simp; omega)).mono le_rfl (by nlinarith) fun r' h => ⟨h.1, by
        rw [h.2, hxb.2]; rfl⟩⟩).mono ?_ ?_ fun _ h => h
  · have := Nat.mul_le_mul_right (2 * prim.uT p) hbn
    omega
  · have := Nat.mul_le_mul_right (prim.uS p) hbn
    exact max_le (by nlinarith) (by nlinarith)

/-- Schoolbook product of lists of length `≤ n`: time `≤ n (6n + 2) U`, space `≤ (5n + 6) W`. -/
theorem bnd_flMulRawC {a b : List ℤ} (ha : Red p a) (hb : Red p b) {n : ℕ}
    (hn : a.length ≤ n ∧ b.length ≤ n) :
    (prim.flMulRawC p a b).Bnd (n * ((6 * n + 2) * prim.uT p)) ((5 * n + 6) * prim.uS p)
      (fun r => Red p r ∧ r.length ≤ a.length + b.length) := by
  have hpass : ∀ (zs : List ℤ) (x : ℤ) (r : List ℤ), Ent p x → zs.length < a.length →
      (Red p r ∧ r.length ≤ b.length + zs.length) →
      ∃ sp, Sized.bits r + sp ≤ (5 * n + 6) * prim.uS p ∧
        (prim.flMulRawPass p b x r).Bnd ((6 * n + 2) * prim.uT p) sp
          (fun r' => Red p r' ∧ r'.length ≤ b.length + (x :: zs).length) := by
    intro zs x r hx hz hI
    refine ⟨(3 * n + 5) * prim.uS p, ?_, ?_⟩
    · have := prim.bits_red_le hI.1 (m := 2 * n) (by omega)
      nlinarith
    · exact (prim.bnd_flMulRawPass hb (m := 2 * n) hn.2 (by omega) hx hI.1 (by omega)).mono
        (by nlinarith) (by nlinarith) fun r' h => ⟨h.1, by simp only [List.length_cons]; omega⟩
  unfold flMulRawC
  refine (Comp.bnd_iterate (Ent p) (fun zs r => Red p r ∧ r.length ≤ b.length + zs.length)
    (fun _ => (6 * n + 2) * prim.uT p) _ a.length hpass a.reverse [] []
    (fun x hx => ha x (List.mem_reverse.1 hx)) (by simp) ⟨red_nil, by simp⟩).mono ?_ le_rfl
    fun r h => ⟨h.1, by simpa [Nat.add_comm] using h.2⟩
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_reverse]
  exact Nat.mul_le_mul_right _ hn.1

/-- **Product** in `𝔽_ℓ[X]` of lists of length `≤ n`: time `≤ n (6n + 2) U`, space
`≤ (5n + 6) W`. -/
theorem bnd_flMulC {a b : List ℤ} (ha : Red p a) (hb : Red p b) {n : ℕ}
    (hn : a.length ≤ n ∧ b.length ≤ n) :
    (prim.flMulC p a b).Bnd (n * ((6 * n + 2) * prim.uT p)) ((5 * n + 6) * prim.uS p)
      (fun r => Red p r ∧ r.length ≤ a.length + b.length) := by
  unfold flMulC
  refine ((prim.bnd_flMulRawC ha hb hn).bind (b := (2 * n + 1) * prim.uS p) fun r hr =>
    ⟨prim.bits_red_le hr.1 (by omega), (bnd_flNormC hr.1).mono le_rfl le_rfl
      fun x h => ⟨h.1, by omega⟩⟩).mono (by simp) ?_ fun _ h => h
  exact max_le le_rfl (by nlinarith)

/-! ### Inverse, long division, remainder -/

/-- The inverse of `c` mod `ℓ` (`|c| ≤ ℓ`): `xgcd`, then one reduction; time `≤ 2U`, space
`≤ 2W`. The Bézout coefficient has `≤ C lg ℓ ≤ κ` bits (it is written within the `xgcd` space). -/
theorem bnd_flInvC {c : ℤ} (hc : c.natAbs ≤ p) :
    (prim.flInvC p c).Bnd (2 * prim.uT p) (2 * prim.uS p) (Ent p) := by
  have hcl : ilg c ≤ lg p := lg_mono hc
  have hk := prim.bnd_prim (prim.xgcd c p).cost (prim.ilg_le_kap p (natAbs_sq_of p hc))
    (prim.ilg_le_kap p (by simpa using Nat.le_self_pow (by norm_num : 2 ≠ 0) p))
  have hfit := (prim.xgcd c p).cost.fits
  have hm : max (ilg c) (ilg (p : ℤ)) ≤ lg p := max_le hcl (by rw [ilg_natCast])
  have hC := prim.one_le_C
  unfold flInvC
  refine (hk.1.bind (t₂ := prim.uT p) (s₂ := prim.uS p) fun v hv =>
    ⟨by subst hv; exact hk.2, ?_⟩).mono (by omega) (by omega) fun _ h => h
  subst hv
  refine prim.bnd_modPC _ ?_
  have h1 : Sized.bits (prim.xgcd c p).val ≤ prim.C * lg p :=
    hfit.trans (Nat.mul_le_mul_left _ hm)
  have h2 : Sized.bits (prim.xgcd c p).val.2.1 ≤ Sized.bits (prim.xgcd c p).val := by
    show _ ≤ Sized.bits (prim.xgcd c p).val.1 +
      (Sized.bits (prim.xgcd c p).val.2.1 + Sized.bits (prim.xgcd c p).val.2.2)
    omega
  have h3 : ilg (prim.xgcd c p).val.2.1 ≤ Sized.bits (prim.xgcd c p).val.2.1 := by
    show max 1 _ ≤ _ + 1
    omega
  unfold kap
  nlinarith [one_le_lg p]

/-- One pass of long division (state `(q, r)`, `|r| ≤ n`, divisor of length `≤ n`): time
`≤ (5n + 2) U`, space `≤ (3n + 6) W`. -/
theorem bnd_flDivPass {b : List ℤ} (hb : Red p b) {n : ℕ} (hbn : b.length ≤ n) {inv x : ℤ}
    (hinv : Ent p inv) (hx : Ent p x) {q r : List ℤ} (hq : Red p q) (hr : Red p r)
    (hrn : r.length ≤ n) :
    (prim.flDivPass p b inv x (q, r)).Bnd ((5 * n + 2) * prim.uT p) ((3 * n + 6) * prim.uS p)
      (fun qr => Red p qr.1 ∧ Red p qr.2 ∧ qr.1.length = q.length + 1 ∧
        qr.2.length ≤ r.length + 1) := by
  have hxr : Red p (x :: r) := red_cons.2 ⟨hx, hr⟩
  have hp0 : 0 < p := by have := two_le_p (p := p); omega
  unfold flDivPass
  dsimp only
  split_ifs with he
  · have hl := ent_getLastD hxr hp0
    refine ((prim.bnd_mulModC hl.natAbs_le hinv.natAbs_le).bind (b := prim.uS p)
      (t₂ := 5 * n * prim.uT p) (s₂ := (3 * n + 5) * prim.uS p) fun c hc =>
      ⟨prim.bits_ent_le p hc.natAbs_le, ?_⟩).mono (by nlinarith) ?_ fun _ h => h
    · refine ((prim.bnd_flSmulRawC hc.natAbs_le hb).bind (b := (n + 1) * prim.uS p)
        (t₂ := 3 * n * prim.uT p) (s₂ := (2 * n + 4) * prim.uS p) fun cb hcb =>
        ⟨prim.bits_red_le hcb.1 (by omega), ?_⟩).mono ?_ ?_ fun _ h => h
      · refine ((prim.bnd_flSubRawC hxr hcb.1 (n := n) (by omega)).bind
          (b := (n + 1) * prim.uS p) (t₂ := 0) (s₂ := (n + 1) * prim.uS p) fun t ht =>
          ⟨prim.bits_red_le ht.1 (by rw [ht.2]; omega), ?_⟩).mono (by simp) ?_ fun _ h => h
        · refine ((bnd_flNormC ht.1).bind (b := (n + 1) * prim.uS p) (t₂ := 0) (s₂ := 0)
            fun r' hr' => ⟨prim.bits_red_le hr'.1 (by rw [ht.2] at hr'; omega),
            Comp.bnd_pure ⟨red_cons.2 ⟨hc, hq⟩, hr'.1, by simp, by
              have := hr'.2; rw [ht.2] at this; simp only [List.length_cons] at this he ⊢
              omega⟩⟩).mono le_rfl ?_ fun _ h => h
          simp
        · exact max_le (by nlinarith) (by nlinarith)
      · have := Nat.mul_le_mul_right (2 * prim.uT p) hbn
        nlinarith
      · have := Nat.mul_le_mul_right (prim.uS p) hbn
        exact max_le (by nlinarith) (by nlinarith)
    · exact max_le (by nlinarith) (by nlinarith)
  · refine ((bnd_flNormC hxr).bind (b := (n + 2) * prim.uS p) (t₂ := 0) (s₂ := 0)
      fun r' hr' => ⟨prim.bits_red_le hr'.1 (by simp at hr'; omega),
      Comp.bnd_pure ⟨red_cons_zero hq, hr'.1, by simp, by simpa using hr'.2⟩⟩).mono
      (by simp) ?_ fun _ h => h
    simp only [add_zero, zero_le, max_eq_right]
    nlinarith

/-- Long division by a list of length `≤ n`, dividend of length `≤ n`: time
`≤ n (5n + 2) U`, space `≤ (5n + 8) W`. -/
theorem bnd_flDivAuxC {b : List ℤ} (hb : Red p b) {n : ℕ} (hbn : b.length ≤ n) {inv : ℤ}
    (hinv : Ent p inv) {a : List ℤ} (ha : Red p a) (han : a.length ≤ n) :
    (prim.flDivAuxC p b inv a).Bnd (n * ((5 * n + 2) * prim.uT p)) ((5 * n + 8) * prim.uS p)
      (fun qr => RL p n qr.1 ∧ RL p n qr.2) := by
  have hpass : ∀ (zs : List ℤ) (x : ℤ) (qr : List ℤ × List ℤ), Ent p x → zs.length < a.length →
      (Red p qr.1 ∧ Red p qr.2 ∧ qr.1.length = zs.length ∧ qr.2.length ≤ zs.length) →
      ∃ sp, Sized.bits qr + sp ≤ (5 * n + 8) * prim.uS p ∧
        (prim.flDivPass p b inv x qr).Bnd ((5 * n + 2) * prim.uT p) sp
          (fun qr' => Red p qr'.1 ∧ Red p qr'.2 ∧ qr'.1.length = (x :: zs).length ∧
            qr'.2.length ≤ (x :: zs).length) := by
    rintro zs x ⟨q, r⟩ hx hz ⟨hq, hr, hql, hrl⟩
    simp only at hq hr hql hrl
    refine ⟨(3 * n + 6) * prim.uS p, ?_, ?_⟩
    · have h1 := prim.bits_red_le hq (m := n) (by omega)
      have h2 := prim.bits_red_le hr (m := n) (by omega)
      show Sized.bits q + Sized.bits r + _ ≤ _
      nlinarith
    · exact (prim.bnd_flDivPass hb hbn hinv hx hq hr (by omega)).mono le_rfl
        le_rfl fun qr' h => ⟨h.1, h.2.1, by simp [h.2.2.1, hql], by
          simp only [List.length_cons]; omega⟩
  unfold flDivAuxC
  refine (Comp.bnd_iterate (Ent p) (fun zs (qr : List ℤ × List ℤ) => Red p qr.1 ∧ Red p qr.2 ∧
    qr.1.length = zs.length ∧ qr.2.length ≤ zs.length) (fun _ => (5 * n + 2) * prim.uT p) _
    a.length hpass a.reverse [] ([], []) (fun x hx => ha x (List.mem_reverse.1 hx)) (by simp)
    ⟨red_nil, red_nil, rfl, le_rfl⟩).mono ?_ le_rfl fun qr h => ⟨⟨h.1, ?_⟩, h.2.1, ?_⟩
  · simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_reverse]
    exact Nat.mul_le_mul_right _ han
  · have := h.2.2.1; simp at this; omega
  · have := h.2.2.2; simp at this; omega

/-- **Long division** in `𝔽_ℓ[X]` (lists of length `≤ n`, `n ≥ 1`): time `≤ 9n² U`, space
`≤ 14 n W`. -/
theorem bnd_flDivModC {a b : List ℤ} (ha : Red p a) (hb : Red p b) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : a.length ≤ n ∧ b.length ≤ n) :
    (prim.flDivModC p a b).Bnd (9 * n ^ 2 * prim.uT p) (14 * n * prim.uS p)
      (fun qr => RL p n qr.1 ∧ RL p n qr.2) := by
  have hp0 : 0 < p := by have := two_le_p (p := p); omega
  unfold flDivModC
  refine ((prim.bnd_flInvC (ent_getLastD hb hp0).natAbs_le).bind (b := prim.uS p)
    (t₂ := n * ((5 * n + 2) * prim.uT p)) (s₂ := (5 * n + 8) * prim.uS p) fun inv hinv =>
    ⟨prim.bits_ent_le p hinv.natAbs_le, ?_⟩).mono ?_ ?_ fun _ h => h
  · refine ((prim.bnd_flDivAuxC hb hn.2 hinv ha hn.1).bind (b := (2 * n + 2) * prim.uS p)
      (t₂ := 0) (s₂ := (n + 1) * prim.uS p) fun qr hqr => ⟨?_, ?_⟩).mono (by simp) ?_
      fun _ h => h
    · have h1 := prim.bits_red_le hqr.1.1 hqr.1.2
      have h2 := prim.bits_red_le hqr.2.1 hqr.2.2
      show Sized.bits qr.1 + Sized.bits qr.2 ≤ _
      nlinarith
    · refine ((bnd_flNormC hqr.1.1).bind (b := (n + 1) * prim.uS p) (t₂ := 0) (s₂ := 0)
        fun q hq => ⟨prim.bits_red_le hq.1 (by have := hqr.1.2; omega),
        Comp.bnd_pure ⟨⟨hq.1, by show q.length ≤ n; have := hqr.1.2; omega⟩, hqr.2⟩⟩).mono le_rfl ?_
        fun _ h => h
      simp
    · exact max_le (by nlinarith) (by nlinarith)
  · nlinarith [Nat.mul_le_mul_right (prim.uT p) (show 1 ≤ n ^ 2 from Nat.one_le_pow _ _ hn1),
      Nat.mul_le_mul_right (prim.uT p) (show n ≤ n ^ 2 from Nat.le_self_pow (by norm_num) n)]
  · exact max_le (by nlinarith) (by nlinarith)

/-- **Remainder** in `𝔽_ℓ[X]`: time `≤ 9n² U`, space `≤ 14 n W`. -/
theorem bnd_flRemC {a b : List ℤ} (ha : Red p a) (hb : Red p b) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : a.length ≤ n ∧ b.length ≤ n) :
    (prim.flRemC p a b).Bnd (9 * n ^ 2 * prim.uT p) (14 * n * prim.uS p) (RL p n) := by
  unfold flRemC
  refine ((prim.bnd_flDivModC ha hb hn1 hn).bind (b := (2 * n + 2) * prim.uS p) (t₂ := 0)
    (s₂ := 0) fun qr hqr => ⟨?_, Comp.bnd_pure hqr.2⟩).mono (by simp) ?_ fun _ h => h
  · have h1 := prim.bits_red_le hqr.1.1 hqr.1.2
    have h2 := prim.bits_red_le hqr.2.1 hqr.2.2
    show Sized.bits qr.1 + Sized.bits qr.2 ≤ _
    nlinarith
  · exact max_le le_rfl (by nlinarith)

/-! ### gcd -/

theorem bnd_flGcdPass {n : ℕ} (hn1 : 1 ≤ n) (ab : List ℤ × List ℤ)
    (h : RL p n ab.1 ∧ RL p n ab.2) :
    (prim.flGcdPass p () ab).Bnd (9 * n ^ 2 * prim.uT p) (14 * n * prim.uS p)
      (fun ab' => RL p n ab'.1 ∧ RL p n ab'.2) := by
  unfold flGcdPass
  split_ifs
  · exact (Comp.bnd_pure (Q := fun ab' : List ℤ × List ℤ => RL p n ab'.1 ∧ RL p n ab'.2)
      h).mono (Nat.zero_le _) (Nat.zero_le _) fun _ h => h
  · refine ((prim.bnd_flRemC h.1.1 h.2.1 hn1 ⟨h.1.2, h.2.2⟩).bind (b := (n + 1) * prim.uS p)
      (t₂ := 0) (s₂ := 0) fun r hr => ⟨prim.bits_red_le hr.1 hr.2,
      Comp.bnd_pure ⟨h.2, hr⟩⟩).mono (by simp) ?_ fun _ h => h
    exact max_le le_rfl (by nlinarith)

/-- Euclid's loop of `fuel` passes on lists of length `≤ n`: time `≤ fuel · 9n² U`, space
`≤ 18 n W`. -/
theorem bnd_flGcdAuxC {n : ℕ} (hn1 : 1 ≤ n) (fuel : ℕ) {a b : List ℤ} (ha : RL p n a)
    (hb : RL p n b) :
    (prim.flGcdAuxC p fuel a b).Bnd (fuel * (9 * n ^ 2 * prim.uT p)) (18 * n * prim.uS p)
      (RL p n) := by
  have hbits : ∀ ab : List ℤ × List ℤ, RL p n ab.1 ∧ RL p n ab.2 →
      Sized.bits ab ≤ 4 * n * prim.uS p := by
    intro ab h
    have h1 := prim.bits_red_le h.1.1 h.1.2
    have h2 := prim.bits_red_le h.2.1 h.2.2
    show Sized.bits ab.1 + Sized.bits ab.2 ≤ _
    nlinarith
  unfold flGcdAuxC
  refine ((Comp.bnd_iterate (fun _ => True) (fun _ (ab : List ℤ × List ℤ) => RL p n ab.1 ∧
    RL p n ab.2) (fun _ => 9 * n ^ 2 * prim.uT p) (18 * n * prim.uS p) fuel
    (fun zs x ab _ _ h => ⟨14 * n * prim.uS p, by have := hbits ab h; nlinarith,
      prim.bnd_flGcdPass hn1 ab h⟩) (List.replicate fuel ()) [] (a, b) (fun _ _ => trivial)
    (by simp) ⟨ha, hb⟩).bind (b := 4 * n * prim.uS p) (t₂ := 0) (s₂ := 0) fun s hs =>
    ⟨hbits s hs, Comp.bnd_pure hs.1⟩).mono (by simp) ?_ fun _ h => h
  exact max_le le_rfl (by nlinarith)

/-- **gcd** in `𝔽_ℓ[X]` (lists of length `≤ n`, `n ≥ 1`): Euclid's `|b| + 1` passes, then
the monic normalisation; time `≤ 22 n³ U`, space `≤ 18 n W`. -/
theorem bnd_flGcdC {n : ℕ} (hn1 : 1 ≤ n) {a b : List ℤ} (ha : RL p n a) (hb : RL p n b) :
    (prim.flGcdC p a b).Bnd (22 * n ^ 3 * prim.uT p) (18 * n * prim.uS p) (RL p n) := by
  have hp0 : 0 < p := by have := two_le_p (p := p); omega
  unfold flGcdC
  refine ((prim.bnd_flGcdAuxC hn1 (b.length + 1) ha hb).bind (b := (n + 1) * prim.uS p)
    (t₂ := 2 * prim.uT p + n * (2 * prim.uT p)) (s₂ := (n + 4) * prim.uS p) fun g hg =>
    ⟨prim.bits_red_le hg.1 hg.2, ?_⟩).mono ?_ ?_ fun _ h => h
  · refine ((prim.bnd_flInvC (ent_getLastD hg.1 hp0).natAbs_le).bind (b := prim.uS p)
      (t₂ := n * (2 * prim.uT p)) (s₂ := (n + 3) * prim.uS p) fun inv hinv =>
      ⟨prim.bits_ent_le p hinv.natAbs_le, ?_⟩).mono le_rfl ?_ fun _ h => h
    · refine ((prim.bnd_flSmulRawC hinv.natAbs_le hg.1).bind (b := (n + 1) * prim.uS p)
        (t₂ := 0) (s₂ := 0) fun r hr => ⟨prim.bits_red_le hr.1 (by rw [hr.2]; exact hg.2),
        (bnd_flNormC hr.1).mono le_rfl le_rfl fun x h => ⟨h.1, by have := hg.2; omega⟩⟩).mono
        ?_ ?_ fun _ h => h
      · have := Nat.mul_le_mul_right (2 * prim.uT p) hg.2
        simpa using this
      · have := Nat.mul_le_mul_right (prim.uS p) hg.2
        exact max_le (by nlinarith) (by nlinarith)
    · exact max_le (by nlinarith) (by nlinarith)
  · have h1 : (b.length + 1) * (9 * n ^ 2 * prim.uT p) ≤ (n + 1) * (9 * n ^ 2 * prim.uT p) :=
      Nat.mul_le_mul_right _ (by have := hb.2; omega)
    have h2 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
    have h4 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn1
    nlinarith
  · exact max_le le_rfl (by nlinarith)

/-! ### Powers mod `g` (square-and-multiply) -/

/-- A remainder mod `G ≠ 0` is stored in fewer entries than `G`. -/
theorem length_rep_mod_lt (A : (ZMod p)[X]) {G : (ZMod p)[X]} (hG : G ≠ 0) :
    (rep p (A % G)).length < (rep p G).length := by
  have hne : rep p G ≠ [] := fun h => hG (rep_eq_nil.1 h)
  have hdB := degree_eq (good_rep G) hne
  rw [toPoly_rep] at hdB
  have hd : (A % G).degree < ((rep p G).length - 1 : ℕ) := hdB ▸ Polynomial.degree_mod_lt A hG
  rw [← toPoly_rep (A % G), degree_lt_iff (good_rep _)] at hd
  have := List.length_pos_iff.2 hne
  omega

theorem bits_rep_le (A : (ZMod p)[X]) {m : ℕ} (h : (rep p A).length ≤ m) :
    Sized.bits (rep p A) ≤ (m + 1) * prim.uS p :=
  prim.bits_red_le (good_rep A).1 h

/-- One pass of square-and-multiply from a state `H mod G` (`G ≠ 0` stored in `≤ n` entries): at
most two products and two remainders; time `≤ 88 n² U` (none for the prefix `0`), space
`≤ 36 n W`. -/
theorem bnd_flPowPass {n : ℕ} (hn1 : 1 ≤ n) {G B₀ : (ZMod p)[X]} (hG : G ≠ 0)
    (hGn : (rep p G).length ≤ n) (m : ℕ) (H : (ZMod p)[X]) :
    (prim.flPowPass p (rep p G) (rep p (B₀ % G)) m (rep p (H % G))).Bnd
      (if m = 0 then 0 else 88 * n ^ 2 * prim.uT p) (36 * n * prim.uS p)
      (fun h => ∃ H', h = rep p (H' % G)) := by
  have hH := length_rep_mod_lt H hG
  have hB := length_rep_mod_lt B₀ hG
  -- a remainder by `G` of a list of length `≤ 2n`
  have hrem : ∀ A : (ZMod p)[X], (rep p A).length ≤ 2 * n →
      (prim.flRemC p (rep p A) (rep p G)).Bnd (9 * (2 * n) ^ 2 * prim.uT p)
        (14 * (2 * n) * prim.uS p) (fun x => x = rep p (A % G) ∧ RL p (2 * n) x) := fun A hA =>
    (prim.bnd_flRemC (good_rep A).1 (good_rep G).1 (by omega) ⟨hA, by omega⟩).det
      (prim.detVal_flRemC A G)
  -- a product of two remainders by `G`
  have hmul : ∀ A B : (ZMod p)[X],
      (prim.flMulC p (rep p (A % G)) (rep p (B % G))).Bnd (n * ((6 * n + 2) * prim.uT p))
        ((5 * n + 6) * prim.uS p)
        (fun x => x = rep p (A % G * (B % G)) ∧ Red p x ∧ x.length ≤ 2 * n) := fun A B =>
    ((prim.bnd_flMulC (good_rep _).1 (good_rep _).1 (n := n)
      ⟨by have := length_rep_mod_lt A hG; omega, by have := length_rep_mod_lt B hG; omega⟩).det
      (prim.detVal_flMulC _ _)).mono le_rfl le_rfl fun x h => ⟨h.1, h.2.1, by
        have := length_rep_mod_lt A hG; have := length_rep_mod_lt B hG; have := h.2.2; omega⟩
  have hU := Nat.mul_le_mul_right (prim.uT p) (show n ≤ n ^ 2 from Nat.le_self_pow (by norm_num) n)
  unfold flPowPass
  split_ifs with hm hev
  · exact (Comp.bnd_pure ⟨H, rfl⟩).mono (Nat.zero_le _) (Nat.zero_le _) fun _ h => h
  · refine ((hmul H H).bind (b := (2 * n + 1) * prim.uS p) (t₂ := 9 * (2 * n) ^ 2 * prim.uT p)
      (s₂ := 28 * n * prim.uS p + (n + 1) * prim.uS p) fun x hx => ⟨prim.bits_red_le hx.2.1
      hx.2.2, ?_⟩).mono ?_ ?_ fun _ h => h
    · rw [hx.1]
      refine ((hrem _ (by rw [← hx.1]; exact hx.2.2)).bind (b := (n + 1) * prim.uS p) (t₂ := 0)
        (s₂ := 0) fun y hy => ⟨?_, Comp.bnd_pure ⟨_, hy.1⟩⟩).mono (by simp) ?_ fun _ h => h
      · rw [hy.1]
        exact prim.bits_rep_le _ (by have := length_rep_mod_lt (H % G * (H % G)) hG; omega)
      · exact max_le (by nlinarith) (by nlinarith)
    · nlinarith
    · exact max_le (by nlinarith) (by nlinarith)
  · refine ((hmul H H).bind (b := (2 * n + 1) * prim.uS p)
      (t₂ := 9 * (2 * n) ^ 2 * prim.uT p + (n * ((6 * n + 2) * prim.uT p) +
        9 * (2 * n) ^ 2 * prim.uT p))
      (s₂ := 31 * n * prim.uS p + (n + 1) * prim.uS p) fun x hx => ⟨prim.bits_red_le hx.2.1
      hx.2.2, ?_⟩).mono ?_ ?_ fun _ h => h
    · rw [hx.1]
      refine ((hrem _ (by rw [← hx.1]; exact hx.2.2)).bind (b := (n + 1) * prim.uS p)
        (t₂ := n * ((6 * n + 2) * prim.uT p) + 9 * (2 * n) ^ 2 * prim.uT p)
        (s₂ := 31 * n * prim.uS p) fun y hy => ⟨?_, ?_⟩).mono le_rfl ?_ fun _ h => h
      · rw [hy.1]
        exact prim.bits_rep_le _ (by have := length_rep_mod_lt (H % G * (H % G)) hG; omega)
      · rw [hy.1]
        refine ((hmul _ B₀).bind (b := (2 * n + 1) * prim.uS p)
          (t₂ := 9 * (2 * n) ^ 2 * prim.uT p) (s₂ := 28 * n * prim.uS p) fun z hz =>
          ⟨prim.bits_red_le hz.2.1 hz.2.2, ?_⟩).mono le_rfl ?_ fun _ h => h
        · rw [hz.1]
          exact ((hrem _ (by rw [← hz.1]; exact hz.2.2)).mono le_rfl (by nlinarith)
            fun w hw => ⟨_, hw.1⟩)
        · exact max_le (by nlinarith) (by nlinarith)
      · exact max_le (by nlinarith) (by nlinarith)
    · nlinarith
    · exact max_le (by nlinarith) (by nlinarith)

/-- `∑` over the exponent prefixes `e / 2^i` (`i < k`) of a cost charged only for nonzero
prefixes is `≤ size(e) · c`. -/
theorem sum_powExps_le (e c : ℕ) :
    ∀ k, ((powExps e k).map fun m => if m = 0 then 0 else c).sum ≤ min k e.size * c
  | 0 => by simp [powExps]
  | k + 1 => by
    rw [powExps_succ, List.map_cons, List.sum_cons]
    have ih := sum_powExps_le e c k
    by_cases hk : k < e.size
    · have : min (k + 1) e.size = min k e.size + 1 := by omega
      rw [this, add_mul, one_mul]
      split_ifs <;> omega
    · have h0 : e / 2 ^ k = 0 := Nat.div_eq_of_lt
        ((Nat.lt_size_self e).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp only [h0, ↓reduceIte, zero_add]
      exact ih.trans (Nat.mul_le_mul_right _ (by omega))

/-- **`Bᵉ mod G`** by square-and-multiply (`G ≠ 0` and `B` stored in `≤ n` entries, `n ≥ 1`):
one remainder, then one pass per bit of `e`; time `≤ 106 n² lg(e) U`, space `≤ 42 n W`. -/
theorem bnd_flPowModC {n : ℕ} (hn1 : 1 ≤ n) (B₀ G : (ZMod p)[X]) (hG : G ≠ 0)
    (hB : (rep p B₀).length ≤ n) (hGn : (rep p G).length ≤ n) (e : ℕ) :
    (prim.flPowModC p (rep p B₀) e (rep p G)).Bnd (106 * n ^ 2 * lg e * prim.uT p)
      (42 * n * prim.uS p) (fun x => x = rep p (B₀ ^ e % G) ∧ x.length < (rep p G).length) := by
  have hrem1 : ∀ A : (ZMod p)[X], (rep p A).length ≤ n →
      (prim.flRemC p (rep p A) (rep p G)).Bnd (9 * n ^ 2 * prim.uT p) (14 * n * prim.uS p)
        (fun x => x = rep p (A % G)) := fun A hA =>
    ((prim.bnd_flRemC (good_rep A).1 (good_rep G).1 hn1 ⟨hA, hGn⟩).det
      (prim.detVal_flRemC A G)).mono le_rfl le_rfl fun x h => h.1
  have hloop : ∀ H : (ZMod p)[X],
      (Comp.iterate (prim.flPowPass p (rep p G) (rep p (B₀ % G))) (powExps e (e + 1))
        (rep p (H % G))).Bnd (e.size * (88 * n ^ 2 * prim.uT p)) (38 * n * prim.uS p)
        (fun _ => True) := by
    intro H
    have h := Comp.bnd_iterate (step := prim.flPowPass p (rep p G) (rep p (B₀ % G)))
      (fun _ => True) (fun _ h => ∃ H', h = rep p (H' % G))
      (fun m => if m = 0 then 0 else 88 * n ^ 2 * prim.uT p) (38 * n * prim.uS p)
      (powExps e (e + 1)).length (fun zs m h _ _ hI => by
        obtain ⟨H', rfl⟩ := hI
        refine ⟨36 * n * prim.uS p, ?_, prim.bnd_flPowPass hn1 hG hGn m H'⟩
        have := prim.bits_rep_le (H' % G) (m := n) (by have := length_rep_mod_lt H' hG; omega)
        nlinarith)
      (powExps e (e + 1)) [] (rep p (H % G)) (fun _ _ => trivial) (by simp) ⟨H, rfl⟩
    exact h.mono ((sum_powExps_le e _ _).trans (Nat.mul_le_mul_right _ (min_le_right _ _)))
      le_rfl fun _ _ => trivial
  have hsz : e.size ≤ lg e := le_max_right _ _
  have hlg := one_le_lg e
  have hlU : n ^ 2 * prim.uT p ≤ n ^ 2 * lg e * prim.uT p := by
    have := Nat.mul_le_mul_left (n ^ 2) hlg
    nlinarith
  have hsU : e.size * (88 * n ^ 2 * prim.uT p) ≤ 88 * (n ^ 2 * lg e * prim.uT p) := by
    have := Nat.mul_le_mul_right (88 * n ^ 2 * prim.uT p) hsz
    nlinarith
  unfold flPowModC flPowAuxC
  have hfin := (prim.detVal_flPowModC B₀ e G)
  unfold flPowModC flPowAuxC at hfin
  refine (((hrem1 B₀ hB).bind (R := fun _ : List ℤ => True) (b := (n + 1) * prim.uS p)
    (t₂ := 9 * n ^ 2 * prim.uT p + e.size * (88 * n ^ 2 * prim.uT p))
    (s₂ := 40 * n * prim.uS p) fun b' hb' => ⟨?_, ?_⟩).det hfin).mono ?_ ?_ fun x h =>
      ⟨h.1, by rw [h.1]; exact length_rep_mod_lt _ hG⟩
  · rw [hb']; exact prim.bits_rep_le _ (by have := length_rep_mod_lt B₀ hG; omega)
  · rw [hb']
    have h1 := prim.detVal_flRemC (p := p) 1 G
    rw [rep_one] at h1
    have hr1 := hrem1 1 (by rw [rep_one]; simpa using hn1)
    rw [rep_one] at hr1
    refine ((hr1.det h1).bind
      (b := (n + 1) * prim.uS p) (t₂ := e.size * (88 * n ^ 2 * prim.uT p))
      (s₂ := 38 * n * prim.uS p) fun h0 hh0 => ⟨?_, ?_⟩).mono le_rfl ?_ fun _ h => h
    · rw [hh0.1]
      exact prim.bits_rep_le _ (by have := length_rep_mod_lt (1 : (ZMod p)[X]) hG; omega)
    · rw [hh0.1]; exact hloop 1
    · exact max_le (by nlinarith) (by nlinarith)
  · nlinarith
  · exact max_le (by nlinarith) (by nlinarith)

/-! ### Derivative, reduction, product of linear factors -/

/-- `[0·a₀, 1·a₁, …]` mod `ℓ` for a list of length `≤ n ≤ ℓ`: time `≤ 2n U`, space
`≤ (n + 4) W`. -/
theorem bnd_flScaleC_zero {l : List ℤ} (hl : Red p l) {n : ℕ} (hln : l.length ≤ n)
    (hnp : n ≤ p) :
    (prim.flScaleC p 0 l).Bnd (n * (2 * prim.uT p)) ((n + 4) * prim.uS p)
      (fun r => Red p r ∧ r.length = l.length) := by
  have hpass : ∀ (zs : List ℤ) (a : ℤ) (rk : List ℤ × ℤ), Ent p a → zs.length < l.length →
      (Red p rk.1 ∧ rk.1.length = zs.length ∧ rk.2 = zs.length) →
      ∃ sp, Sized.bits rk + sp ≤ (n + 4) * prim.uS p ∧
        (prim.flScalePass p a rk).Bnd (2 * prim.uT p) sp
          (fun rk' => Red p rk'.1 ∧ rk'.1.length = (a :: zs).length ∧
            rk'.2 = (a :: zs).length) := by
    rintro zs a ⟨r, k⟩ ha hz ⟨hr, hrl, hk⟩
    simp only at hr hrl hk
    have hkp : k.natAbs ≤ p := by rw [hk]; simp; omega
    refine ⟨2 * prim.uS p, ?_, ?_⟩
    · have h1 := prim.bits_red_le hr (m := n) (by omega)
      have h2 := prim.bits_ent_le p hkp
      show Sized.bits r + Sized.bits k + _ ≤ _
      nlinarith
    · unfold flScalePass
      exact ((prim.bnd_mulModC hkp ha.natAbs_le).bind (b := prim.uS p) (t₂ := 0) (s₂ := 0)
        fun x hx => ⟨prim.bits_ent_le p hx.natAbs_le, Comp.bnd_pure ⟨red_append hr
          (fun z hz => by simp at hz; rw [hz]; exact hx), by simp [hrl], by simp [hk]⟩⟩).mono
        (by simp) (max_le le_rfl (by omega)) fun _ h => h
  unfold flScaleC
  refine ((Comp.bnd_iterate (Ent p) (fun zs (rk : List ℤ × ℤ) => Red p rk.1 ∧
    rk.1.length = zs.length ∧ rk.2 = zs.length) (fun _ => 2 * prim.uT p) _ l.length hpass l []
    ([], 0) hl (by simp) ⟨red_nil, rfl, rfl⟩).bind (b := (n + 2) * prim.uS p) (t₂ := 0)
    (s₂ := 0) fun s hs => ⟨?_, Comp.bnd_pure ⟨hs.1, by simpa using hs.2.1⟩⟩).mono ?_ ?_
    fun _ h => h
  · have h1 := prim.bits_red_le hs.1 (m := n) (by simp at hs; omega)
    have h2 := prim.bits_ent_le p (a := s.2) (by rw [hs.2.2]; simp; omega)
    show Sized.bits s.1 + Sized.bits s.2 ≤ _
    nlinarith
  · simp only [List.map_const', List.sum_replicate, smul_eq_mul, add_zero]
    exact Nat.mul_le_mul_right _ hln
  · exact max_le le_rfl (by nlinarith)

/-- **Formal derivative** in `𝔽_ℓ[X]` of a list of length `≤ n ≤ ℓ`: time `≤ 2n U`, space
`≤ (n + 4) W`. -/
theorem bnd_flDerivC {l : List ℤ} (hl : Red p l) {n : ℕ} (hln : l.length ≤ n) (hnp : n ≤ p) :
    (prim.flDerivC p l).Bnd (n * (2 * prim.uT p)) ((n + 4) * prim.uS p) (RL p n) := by
  unfold flDerivC
  refine ((prim.bnd_flScaleC_zero hl hln hnp).bind (b := (n + 1) * prim.uS p) (t₂ := 0)
    (s₂ := 0) fun s hs => ⟨prim.bits_red_le hs.1 (by omega), ?_⟩).mono (by simp) ?_
    fun _ h => h
  · have ht : Red p s.tail := fun x hx => hs.1 x (List.mem_of_mem_tail hx)
    exact (bnd_flNormC ht).mono le_rfl le_rfl fun x h => ⟨h.1, by
      have := h.2; simp only [List.length_tail] at this; omega⟩
  · exact max_le le_rfl (by nlinarith)

/-- **Reduction mod `ℓ`** of an integer polynomial with `n` coefficients of `≤ A` bits
(`lg ℓ ≤ A`): `n` divisions; time `≤ n C A²`, space `≤ (n + 2) W + C A`. -/
theorem bnd_flRedC {l : List ℤ} {n A : ℕ} (hln : l.length ≤ n) (hA : ∀ a ∈ l, ilg a ≤ A)
    (hp : lg p ≤ A) :
    (prim.flRedC p l).Bnd (n * (prim.C * A ^ 2)) ((n + 2) * prim.uS p + prim.C * A) (RL p n) := by
  unfold flRedC
  refine ((prim.bnd_flMapC (sf := prim.C * A + prim.uS p) (by omega) l fun a ha =>
    (prim.bnd_modPC_gen a (hA a ha) hp).mono le_rfl (by omega) fun _ h => h).bind
    (b := (n + 1) * prim.uS p) (t₂ := 0) (s₂ := 0) fun r hr =>
    ⟨prim.bits_red_le hr.1 (by omega), (bnd_flNormC hr.1).mono le_rfl le_rfl
      fun x h => ⟨h.1, by omega⟩⟩).mono ?_ ?_ fun _ h => h
  · simpa using Nat.mul_le_mul_right _ hln
  · have := Nat.mul_le_mul_right (prim.uS p) hln
    exact max_le (by nlinarith) (by nlinarith)

/-- **`∏(X − sₘ)`** over `≤ k` entries of `𝔽_ℓ`: one negation and one product per root, the
product growing by one degree per pass; with `n = 2k + 2`, time `≤ k · 9n² U`, space
`≤ 14 n W`. -/
theorem bnd_flProdLinC {s : List ℤ} (hs : Red p s) {k : ℕ} (hk : s.length ≤ k) :
    (prim.flProdLinC p s).Bnd (k * (9 * (2 * k + 2) ^ 2 * prim.uT p))
      (14 * (2 * k + 2) * prim.uS p) (fun r => Red p r ∧ r.length ≤ 2 * s.length + 1) := by
  set n := 2 * k + 2 with hn
  have hn1 : 1 ≤ n := by omega
  have hpass : ∀ (zs : List ℤ) (u : ℤ) (r : List ℤ), Ent p u → zs.length < s.length →
      (Red p r ∧ r.length ≤ 2 * zs.length + 1) →
      ∃ sp, Sized.bits r + sp ≤ 14 * n * prim.uS p ∧
        (prim.flProdLinPass p u r).Bnd (9 * n ^ 2 * prim.uT p) sp
          (fun r' => Red p r' ∧ r'.length ≤ 2 * (u :: zs).length + 1) := by
    intro zs u r hu hz hI
    refine ⟨(5 * n + 7) * prim.uS p, ?_, ?_⟩
    · have := prim.bits_red_le hI.1 (m := n) (by omega)
      nlinarith
    · unfold flProdLinPass
      refine ((prim.bnd_negModC hu.natAbs_le).bind (b := prim.uS p)
        (t₂ := n * ((6 * n + 2) * prim.uT p)) (s₂ := (5 * n + 6) * prim.uS p) fun v hv =>
        ⟨prim.bits_ent_le p hv.natAbs_le, (prim.bnd_flMulC (red_cons.2 ⟨hv, red_cons.2
          ⟨⟨by norm_num, by exact_mod_cast one_lt_p (p := p)⟩, red_nil⟩⟩) hI.1 (n := n)
          ⟨by simp; omega, by omega⟩).mono le_rfl le_rfl fun r' h => ⟨h.1, by
            have := h.2; simp only [List.length_cons, List.length_nil] at this ⊢; omega⟩⟩).mono
        ?_ ?_ fun _ h => h
      · have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn1
        nlinarith [Nat.mul_le_mul_right (prim.uT p) h1,
          Nat.mul_le_mul_right (prim.uT p) (show n ≤ n ^ 2 from Nat.le_self_pow (by norm_num) n)]
      · exact max_le (by nlinarith) (by nlinarith)
  unfold flProdLinC
  refine (Comp.bnd_iterate (Ent p) (fun zs r => Red p r ∧ r.length ≤ 2 * zs.length + 1)
    (fun _ => 9 * n ^ 2 * prim.uT p) _ s.length hpass s.reverse [] [1]
    (fun x hx => hs x (List.mem_reverse.1 hx)) (by simp)
    ⟨red_cons.2 ⟨⟨by norm_num, by exact_mod_cast one_lt_p (p := p)⟩, red_nil⟩, by simp⟩).mono ?_
    le_rfl fun r h => ⟨h.1, by simpa using h.2⟩
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_reverse]
  exact Nat.mul_le_mul_right _ hk

end Primitives

end IntegerFactorization
