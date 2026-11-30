import IntegerFactorization.Sec6.ZPolyComp

/-!
# Costs of the loops mod `(3ⁿ, f̃)` (Lemma 5.2, PDF p. 43)

The routines of `Sec6/ZPolyComp.lean` (`zRedC`, `zLinC`, `zMulC`, `zRemC`) are compositions of
the §2.1 integer primitives (PDF p. 7: "Addition, multiplication, division with remainder … on
`n`-bit integers run deterministically in `O(n²)` bit operations and `O(n)` space"); the paper
states no cost for them (it states only the lemma's total, p. 43), docs/costs.md §C. Here
each is proved to return its value on every coin sequence (`Comp.DetB`) in time a count of
elementary steps times `U = zU E = 3 C E²` and space `O(L)·(E+1) + W` (`W = zW E = (C+8)E`), for
lists of `≤ L` entries in `[0, 3ⁿ)` and a bit bound `E` with `4 · 9ⁿ ≤ 2^E`.

Also: `Comp.NoCoins` (the computation reads no coins: it returns the same result with the same
cost on every coin sequence), closed under `pure`, `charge`, `bind` and the overwrite loop, and
`Comp.DetB.iterate_T` (the overwrite loop with a per-entry time bound).
-/

namespace IntegerFactorization

open Polynomial
open scoped _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-- `c` reads no coins: its result and cost are the same on every coin sequence. -/
def NoCoins (c : Comp α) : Prop := ∀ ω ω', c ω = c ω'

theorem noCoins_pure (a : α) : (Comp.pure a).NoCoins := fun _ _ => rfl

theorem noCoins_charge (t s : ℕ∞) (a : α) : (Comp.charge t s a).NoCoins := fun _ _ => rfl

theorem _root_.IntegerFactorization.DetCost.noCoins_run {α : Type} [Sized α] {v : α} {t s : ℕ}
    (k : DetCost v t s) : k.run.NoCoins := noCoins_charge _ _ _

theorem DetVal.noCoins {c : Comp α} {v : α} (h : c.DetVal v) : c.NoCoins := by
  obtain ⟨k, hk⟩ := h
  intro ω ω'; rw [hk ω, hk ω']

theorem noCoins_seqWith (k : α → Cost → Cost → Cost) {c : Comp α} {f : α → Comp β}
    (hc : c.NoCoins) (hf : ∀ x, (f x).NoCoins) : (seqWith k c f).NoCoins := by
  intro ω ω'
  simp only [seqWith]
  rw [hc (evens ω) (evens ω')]
  rcases c (evens ω') with _ | ⟨x, q⟩
  · rfl
  · simp only [Option.bind_some]; rw [hf x (odds ω) (odds ω')]

theorem noCoins_bind [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.NoCoins)
    (hf : ∀ x, (f x).NoCoins) : (c >>=ᶜ f).NoCoins := by
  rw [bind_eq_seqWith]; exact noCoins_seqWith _ hc hf

theorem noCoins_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ}
    (hs : ∀ x s, (step x s).NoCoins) : ∀ (xs : List γ) (s : σ), (Comp.iterate step xs s).NoCoins
  | [], s => noCoins_pure s
  | _ :: xs, _ => noCoins_seqWith _ (hs _ _) fun s' => noCoins_iterate hs xs s'

theorem noCoins_ite {p : Prop} [Decidable p] {c₁ c₂ : Comp α} (h₁ : c₁.NoCoins)
    (h₂ : c₂.NoCoins) : (if p then c₁ else c₂).NoCoins := by
  split_ifs <;> assumption

theorem NoCoins.meas {c : Comp α} (h : c.NoCoins) : c.Meas := by
  have : c = fun _ => c (fun _ => false) := funext fun ω => h ω _
  rw [this]; exact meas_of_const _

/-- **The overwrite loop, deterministic passes, per-entry time**: as `DetB.iterate_mem`, with the
time of the pass on `x` bounded by `T x`; the loop's time is `∑_{x ∈ xs} T x`. -/
theorem DetB.iterate_T {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (g : γ → σ → σ)
    (I : ℕ → σ → Prop) (K : ℕ) (T : γ → ℕ) (S : ℕ) (ok : γ → Prop)
    (h : ∀ k x s, ok x → k < K → I k s → I (k + 1) (g x s) ∧
      ∃ sp, DetB (step x s) (g x s) (T x) sp ∧ Sized.bits s + sp ≤ S) :
    ∀ (xs : List γ) (k : ℕ) (s : σ), (∀ x ∈ xs, ok x) → k + xs.length ≤ K → I k s →
      DetB (Comp.iterate step xs s) (xs.foldl (fun s x => g x s) s) (xs.map T).sum S
  | [], k, s, _, _, _ => (detB_pure s).mono (by simp) (Nat.zero_le _)
  | x :: xs, k, s, hok, hk, hs => by
    simp only [List.length_cons] at hk
    obtain ⟨hI, sp, hd, hS⟩ := h k x s (hok x (by simp)) (by omega) hs
    have ih := DetB.iterate_T g I K T S ok h xs (k + 1) (g x s)
      (fun y hy => hok y (by simp [hy])) (by omega) hI
    refine ⟨fun ω => ?_, fun ω => ?_, fun ω => ?_⟩
    · rw [out_iterate_cons, hd.out, Option.bind_some, ih.out, List.foldl_cons]
    · rw [time_iterate_cons]
      obtain ⟨q, hq, hqt, -⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some, List.map_cons, List.sum_cons]
      have := ih.time (odds ω)
      calc q.time + (Comp.iterate step xs (g x s)).time (odds ω)
          ≤ (T x : ℕ∞) + (((xs.map T).sum : ℕ) : ℕ∞) := add_le_add hqt this
        _ = ((T x + (xs.map T).sum : ℕ) : ℕ∞) := by push_cast; rfl
    · rw [space_iterate_cons]
      obtain ⟨q, hq, -, hqs⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some]
      refine max_le ?_ (ih.space (odds ω))
      calc (Sized.bits s : ℕ∞) + q.space ≤ (Sized.bits s : ℕ∞) + (sp : ℕ∞) :=
            add_le_add le_rfl hqs
        _ = ((Sized.bits s + sp : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ (S : ℕ∞) := by exact_mod_cast hS

theorem foldl_push {γ : Type} (v : γ → α) : ∀ (xs : List γ) (l : List α),
    xs.foldl (fun l x => l ++ [v x]) l = l ++ xs.map v
  | [], l => by simp
  | x :: xs, l => by
    rw [List.foldl_cons, foldl_push v xs, List.map_cons, List.append_assoc]; rfl

end Comp

open ZPoly FlPoly

namespace ZPoly

theorem bits_list_fits {E : ℕ} {l : List ℤ} (h : ∀ a ∈ l, Fits E a) :
    Sized.bits l ≤ l.length * (E + 1) + 1 :=
  LapCost.bits_list_le fun a ha => bits_le_of_fits (h a ha)

/-- **A loop appending `h x` for each `x`** (each `h x` deterministic, results of `≤ E` bits). -/
theorem detB_pushLoop {γ : Type} {h : γ → Comp ℤ} {v : γ → ℤ} {t s E : ℕ} (xs : List γ)
    (hf : ∀ x ∈ xs, Comp.DetB (h x) (v x) t s ∧ Fits E (v x)) :
    Comp.DetB (Comp.iterate (Comp.pushPass h) xs []) (xs.map v) (xs.length * t)
      ((xs.length + 1) * (E + 1) + s) := by
  have hit := Comp.DetB.iterate_mem (step := Comp.pushPass h) (fun x acc => acc ++ [v x])
    (fun k acc => acc.length = k ∧ ∀ y ∈ acc, Fits E y) xs.length t
    ((xs.length + 1) * (E + 1) + s) (fun x => Comp.DetB (h x) (v x) t s ∧ Fits E (v x))
    (fun k x acc hx hk hI => by
      refine ⟨⟨by simp [hI.1], fun y hy => ?_⟩, max s (Sized.bits (v x) + 0), ?_, ?_⟩
      · rcases List.mem_append.1 hy with hy | hy
        · exact hI.2 y hy
        · rw [List.mem_singleton.1 hy]; exact hx.2
      · exact (hx.1.bind (Comp.detB_pure (acc ++ [v x]))).mono (by simp) le_rfl
      · have h1 := bits_list_fits hI.2
        have h2 := bits_le_of_fits hx.2
        rw [hI.1] at h1
        have h3 : (k + 1) * (E + 1) ≤ xs.length * (E + 1) := Nat.mul_le_mul_right _ hk
        have h4 : max s (Sized.bits (v x) + 0) ≤ s + (E + 1) := max_le (by omega) (by omega)
        nlinarith) xs 0 [] hf (by simp) ⟨rfl, by simp⟩
  rw [Comp.foldl_push, List.nil_append] at hit
  exact hit

/-- **`flMapC`, deterministic entries.** -/
theorem detB_flMapC {f : ℤ → Comp ℤ} {g : ℤ → ℤ} {t s E : ℕ} (l : List ℤ)
    (hf : ∀ a ∈ l, Comp.DetB (f a) (g a) t s ∧ Fits E (g a)) :
    Comp.DetB (Primitives.flMapC f l) (l.map g) (l.length * t)
      ((l.length + 1) * (E + 1) + s) :=
  detB_pushLoop l hf

/-- **`flZipC`, deterministic entries** (lists of `≤ n` entries, results of `≤ E` bits). -/
theorem detB_flZipC {f : ℤ → ℤ → Comp ℤ} {g : ℤ → ℤ → ℤ} {t s E n : ℕ} {a b : List ℤ}
    (hf : ∀ x ∈ a, ∀ y ∈ b, Comp.DetB (f x y) (g x y) t s ∧ Fits E (g x y))
    (hn : a.length ≤ n ∧ b.length ≤ n) :
    Comp.DetB (Primitives.flZipC f a b) (zipV g a b) (n * t) ((n + 1) * (E + 1) + 1 + s) := by
  have hz : (a.zip b).length ≤ n := by rw [List.length_zip]; omega
  have hloop := detB_pushLoop (h := fun xy : ℤ × ℤ => f xy.1 xy.2)
    (v := fun xy => g xy.1 xy.2) (t := t) (s := s) (E := E) (a.zip b)
    (fun xy hxy => hf _ (List.of_mem_zip hxy).1 _ (List.of_mem_zip hxy).2)
  have hfit : ∀ y ∈ (a.zip b).map (fun xy => g xy.1 xy.2), Fits E y := by
    intro y hy
    obtain ⟨xy, hxy, rfl⟩ := List.mem_map.1 hy
    exact (hf _ (List.of_mem_zip hxy).1 _ (List.of_mem_zip hxy).2).2
  have hbits := bits_list_fits hfit
  rw [List.length_map] at hbits
  unfold Primitives.flZipC
  rw [Primitives.zipV_eq_zip]
  refine (hloop.bind (f := fun r => Comp.pure (r ++ List.drop b.length a ++ List.drop a.length b))
    (Comp.detB_pure _)).mono ?_ ?_
  · simpa using Nat.mul_le_mul_right t hz
  · have h1 : ((a.zip b).length + 1) * (E + 1) ≤ (n + 1) * (E + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (a.zip b).length * (E + 1) ≤ n * (E + 1) := Nat.mul_le_mul_right _ hz
    refine max_le (by omega) ?_
    nlinarith

theorem fits_mono {E E' : ℕ} (h : E ≤ E') {a : ℤ} (ha : Fits E a) : Fits E' a :=
  lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) h)

theorem fits_of_le {E A : ℕ} (hA : A < 2 ^ E) {a : ℤ} (ha : a.natAbs ≤ A) : Fits E a :=
  lt_of_le_of_lt ha hA

theorem red3_natAbs {n : ℕ} {l : List ℤ} (h : Red3 n l) {a : ℤ} (ha : a ∈ l) :
    a.natAbs < 3 ^ n := by
  obtain ⟨h0, h1⟩ := h a ha
  have h2 : (a.natAbs : ℤ) < ((3 ^ n : ℕ) : ℤ) := by
    push_cast; rw [abs_of_nonneg h0]; exact h1
  exact_mod_cast h2

/-- The bit bound for one pass mod `3ⁿ`: `4 · 9ⁿ ≤ 2^E`. -/
def ZOK (n E : ℕ) : Prop := 4 * 9 ^ n ≤ 2 ^ E

theorem nine_pow (n : ℕ) : (9 : ℕ) ^ n = 3 ^ n * 3 ^ n := by
  rw [← mul_pow]; norm_num

theorem ZOK.fits {n E : ℕ} (h : ZOK n E) {a : ℤ} (ha : a.natAbs ≤ 2 * 9 ^ n) : Fits E a :=
  fits_of_le (by unfold ZOK at h; have := Nat.one_le_pow n 9 (by norm_num); omega) ha

theorem ZOK.one_le {n E : ℕ} (h : ZOK n E) : 1 ≤ E := by
  by_contra h0
  have : E = 0 := by omega
  unfold ZOK at h; rw [this] at h
  have := Nat.one_le_pow n 9 (by norm_num); omega

theorem ZOK.fits_three_pow {n E : ℕ} (h : ZOK n E) : Fits E (3 ^ n) := by
  refine h.fits ?_
  rw [Int.natAbs_pow]
  have : (3 : ℕ) ^ n ≤ 9 ^ n := Nat.pow_le_pow_left (by norm_num) n
  simp only [Int.reduceAbs] at *
  omega

theorem le_nine {n : ℕ} {a : ℤ} (ha : a.natAbs ≤ 3 ^ n) : a.natAbs ≤ 2 * 9 ^ n := by
  have : (3 : ℕ) ^ n ≤ 9 ^ n := Nat.pow_le_pow_left (by norm_num) n
  omega

theorem le_nine_mul {n : ℕ} {a b : ℤ} (ha : a.natAbs ≤ 3 ^ n) (hb : b.natAbs ≤ 3 ^ n) :
    (a * b).natAbs ≤ 2 * 9 ^ n := by
  rw [Int.natAbs_mul, nine_pow]
  have := Nat.mul_le_mul ha hb
  omega

theorem le_nine_add {n : ℕ} {a b : ℤ} (ha : a.natAbs ≤ 3 ^ n) (hb : b.natAbs ≤ 3 ^ n) :
    (a + b).natAbs ≤ 2 * 9 ^ n := by
  have h1 := Int.natAbs_add_le a b
  have : (3 : ℕ) ^ n ≤ 9 ^ n := Nat.pow_le_pow_left (by norm_num) n
  omega

theorem le_nine_subMul {n : ℕ} {t s c : ℤ} (ht : t.natAbs ≤ 3 ^ n) (hs : s.natAbs ≤ 3 ^ n)
    (hc : c.natAbs ≤ 3 ^ n) : (s - t * c).natAbs ≤ 2 * 9 ^ n := by
  have h1 := Int.natAbs_sub_le s (t * c)
  rw [Int.natAbs_mul] at h1
  have h2 := Nat.mul_le_mul ht hc
  have h3 : (3 : ℕ) ^ n ≤ 9 ^ n := Nat.pow_le_pow_left (by norm_num) n
  rw [nine_pow] at h3 ⊢
  omega

theorem red3_le {n : ℕ} {l : List ℤ} (h : Red3 n l) {a : ℤ} (ha : a ∈ l) : a.natAbs ≤ 3 ^ n :=
  (red3_natAbs h ha).le

theorem red3_pad {n : ℕ} {a : List ℤ} (ha : Red3 n a) (k : ℕ) : Red3 n (pad a k) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact ha x hx
  · rw [(List.mem_replicate.1 hx).2]; exact ⟨le_rfl, by positivity⟩

theorem red3_mono {n n' : ℕ} (h : n ≤ n') {l : List ℤ} (hl : Red3 n l) : Red3 n' l :=
  fun a ha => ⟨(hl a ha).1, lt_of_lt_of_le (hl a ha).2 (pow_le_pow_right₀ (by norm_num) h)⟩

theorem red3_fits {n E : ℕ} (h : ZOK n E) {l : List ℤ} (hl : Red3 n l) : ∀ a ∈ l, Fits E a :=
  fun _ ha => h.fits (le_nine (red3_le hl ha))

/-- `linV`'s value: `a − t b` in `(ℤ/3ⁿ)[X]`, entries in `[0, 3ⁿ)`, length `max |a| |b|`. -/
theorem linV_spec (n : ℕ) (t : ℤ) {a b : List ℤ} (ha : Red3 n a) (hb : Red3 n b) :
    zp n (linV n t a b) = zp n a - C (t : ZMod (3 ^ n)) * zp n b ∧ Red3 n (linV n t a b) ∧
      (linV n t a b).length = max a.length b.length := by
  have hl : b.length ≤ (pad a b.length).length := by rw [length_pad]; omega
  refine ⟨?_, red3_zipV (fun x y => emod_three_pow n _) _ _ (red3_pad ha _) hb, ?_⟩
  · rw [linV, zp_zipV_sub n t _ _ hl, zp, zp, toPolyR_pad]; rfl
  · rw [linV, Primitives.zipV_eq_zip]
    simp [List.length_zip, length_pad]

end ZPoly

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-- **Reduction mod `3ⁿ`** of `≤ L` entries of `≤ E` bits: `|l|` divisions. -/
theorem detB_zRedC (n : ℕ) {E : ℕ} (hE : 1 ≤ E) (h3 : Fits E (3 ^ n)) (l : List ℤ)
    (hl : ∀ a ∈ l, Fits E a) :
    DetB (prim.zRedC n l) (l.map (· % 3 ^ n)) (l.length * (prim.C * E ^ 2))
      ((l.length + 1) * (E + 1) + (prim.C * E + 2 * (E + 1))) :=
  detB_flMapC l fun a ha => ⟨prim.detB_mod3C n hE (hl a ha) h3, fits_mod h3 a⟩

theorem zRedC_spec (n : ℕ) (l : List ℤ) :
    zp n (l.map (· % 3 ^ n)) = zp n l ∧ Red3 n (l.map (· % 3 ^ n)) ∧
      (l.map (· % 3 ^ n)).length = l.length :=
  ⟨zp_map_mod n l, fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha; exact emod_three_pow n x, by simp⟩

theorem detB_subMulMod3C_and_fits {n E : ℕ} (hE : ZOK n E) {t s c : ℤ} (ht : t.natAbs ≤ 3 ^ n)
    (hs : s.natAbs ≤ 3 ^ n) (hc : c.natAbs ≤ 3 ^ n) :
    DetB (prim.subMulMod3C n t s c) (subMulV n t s c) (prim.zU E) (prim.zW E) ∧
      Fits E (subMulV n t s c) := by
  refine ⟨prim.detB_subMulMod3C n hE.one_le (hE.fits (le_nine ht)) (hE.fits (le_nine hs))
    (hE.fits (le_nine hc)) (hE.fits (le_nine_mul ht hc)) (hE.fits (le_nine_subMul ht hs hc))
    hE.fits_three_pow, fits_mod hE.fits_three_pow _⟩

/-- **`a − t b` mod `3ⁿ`** (`|t| ≤ 3ⁿ`, entries in `[0, 3ⁿ)`, lists of `≤ L` entries). -/
theorem detB_zLinC {n E : ℕ} (hE : ZOK n E) {t : ℤ} (ht : t.natAbs ≤ 3 ^ n) {a b : List ℤ}
    (ha : Red3 n a) (hb : Red3 n b) {L : ℕ} (hL : a.length ≤ L ∧ b.length ≤ L) :
    DetB (prim.zLinC n t a b) (linV n t a b) (L * prim.zU E)
      ((L + 1) * (E + 1) + 1 + prim.zW E) := by
  have hp := red3_pad ha b.length
  exact detB_flZipC (fun x hx y hy => prim.detB_subMulMod3C_and_fits hE ht (red3_le hp hx)
      (red3_le hb hy))
    ⟨by rw [length_pad]; omega, hL.2⟩

theorem detB_mulMod3C_and_fits {n E : ℕ} (hE : ZOK n E) {x y : ℤ} (hx : x.natAbs ≤ 3 ^ n)
    (hy : y.natAbs ≤ 3 ^ n) :
    DetB (prim.mulMod3C n x y) (mulV n x y) (prim.zU E) (prim.zW E) ∧ Fits E (mulV n x y) :=
  ⟨prim.detB_mulMod3C n hE.one_le (hE.fits (le_nine hx)) (hE.fits (le_nine hy))
    (hE.fits (le_nine_mul hx hy)) hE.fits_three_pow, fits_mod hE.fits_three_pow _⟩

theorem detB_addMod3C_and_fits {n E : ℕ} (hE : ZOK n E) {x y : ℤ} (hx : x.natAbs ≤ 3 ^ n)
    (hy : y.natAbs ≤ 3 ^ n) :
    DetB (prim.addMod3C n x y) (addV n x y) (prim.zU E) (prim.zW E) ∧ Fits E (addV n x y) :=
  ⟨prim.detB_addMod3C n hE.one_le (hE.fits (le_nine hx)) (hE.fits (le_nine hy))
    (hE.fits (le_nine_add hx hy)) hE.fits_three_pow, fits_mod hE.fits_three_pow _⟩

theorem red3_mulPassV {n : ℕ} {b r : List ℤ} (hr : Red3 n r) (x : ℤ) :
    Red3 n (mulPassV n b x r) := by
  refine red3_zipV (fun x y => emod_three_pow n _) _ _ ?_ ?_
  · intro z hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    exact emod_three_pow n _
  · intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨le_rfl, by positivity⟩
    · exact hr z hz

theorem length_mulPassV (n : ℕ) (b r : List ℤ) (x : ℤ) :
    (mulPassV n b x r).length = max b.length (r.length + 1) := by
  rw [mulPassV, Primitives.zipV_eq_zip]
  simp only [List.length_append, List.length_map, List.length_zip, List.length_drop,
    List.length_cons]
  omega

/-- **Product mod `3ⁿ`** (schoolbook) of lists of `≤ L` entries in `[0, 3ⁿ)`: `|a|` passes of
`≤ 3L` steps. -/
theorem detB_zMulC {n E : ℕ} (hE : ZOK n E) {a b : List ℤ} (ha : Red3 n a) (hb : Red3 n b)
    {L : ℕ} (hL : a.length ≤ L ∧ b.length ≤ L) :
    DetB (prim.zMulC n a b) (polyMulV n a b) (L * (3 * L * prim.zU E))
      ((5 * L + 2) * (E + 1) + 3 + prim.zW E) := by
  have hE1 := hE.one_le
  have hit := DetB.iterate_mem (step := prim.zMulPass n b) (fun x r => mulPassV n b x r)
    (fun j r => Red3 n r ∧ r.length ≤ j + b.length) L (3 * L * prim.zU E)
    ((5 * L + 2) * (E + 1) + 3 + prim.zW E) (fun x => 0 ≤ x ∧ x < 3 ^ n)
    (fun j x r hx hj hI => by
      have hxl : x.natAbs ≤ 3 ^ n := by
        have : x.natAbs < 3 ^ n := red3_natAbs (l := [x]) (fun y hy => by
          simp at hy; rw [hy]; exact hx) (by simp)
        omega
      have hr0 : Red3 n (0 :: r) := by
        intro z hz; simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨le_rfl, by positivity⟩
        · exact hI.1 z hz
      have hxb : Red3 n (b.map (mulV n x)) := by
        intro z hz; obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz; exact emod_three_pow n _
      refine ⟨⟨red3_mulPassV hI.1 x, by rw [length_mulPassV]; omega⟩,
        (3 * L + 2) * (E + 1) + 2 + prim.zW E, ?_, ?_⟩
      · have h1 := detB_flMapC (E := E) b fun y hy => prim.detB_mulMod3C_and_fits hE hxl
          (red3_le hb hy)
        have h2 := detB_flZipC (n := 2 * L) (f := prim.addMod3C n) (g := addV n)
          (a := b.map (mulV n x)) (b := 0 :: r)
          (fun u hu v hv => prim.detB_addMod3C_and_fits hE (red3_le hxb hu) (red3_le hr0 hv))
          ⟨by simp; omega, by simp; omega⟩
        have hbits := bits_list_fits (red3_fits hE hxb)
        simp only [List.length_map] at hbits
        refine (h1.bind h2).mono ?_ ?_
        · have := Nat.mul_le_mul_right (prim.zU E) hL.2
          nlinarith
        · have h3 : (b.length + 1) * (E + 1) ≤ (L + 1) * (E + 1) := Nat.mul_le_mul_right _
            (by omega)
          have h4 : b.length * (E + 1) ≤ L * (E + 1) := Nat.mul_le_mul_right _ hL.2
          refine max_le (by nlinarith) (by nlinarith)
      · have hbits := bits_list_fits (red3_fits hE hI.1)
        have h4 : r.length * (E + 1) ≤ (2 * L) * (E + 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith)
    a.reverse 0 [] (fun x hx => ha x (List.mem_reverse.1 hx)) (by simp; omega)
    ⟨fun _ h => by simp at h, by simp⟩
  refine hit.mono ?_ le_rfl
  simp only [List.length_reverse]
  exact Nat.mul_le_mul_right _ hL.1

theorem red3_remPassV {n : ℕ} {fl r : List ℤ} (hfl : Red3 n fl) (hr : Red3 n r) {x : ℤ}
    (hx : 0 ≤ x ∧ x < 3 ^ n) : Red3 n (remPassV n fl x r) := by
  have hxr : Red3 n (x :: r) := by
    intro z hz; simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact hr z hz
  unfold remPassV
  split_ifs
  · exact red3_zipV (fun x y => emod_three_pow n _) _ _
      (fun z hz => hxr z (List.mem_of_mem_dropLast hz)) hfl
  · exact hxr

/-- **Remainder by the monic `Xᵈ + fl` mod `3ⁿ`** (`|fl| ≤ d`, `|a| ≤ L`, entries in
`[0, 3ⁿ)`): `|a|` passes of `≤ d` steps. -/
theorem detB_zRemC {n E : ℕ} (hE : ZOK n E) {fl a : List ℤ} (hfl : Red3 n fl) (ha : Red3 n a)
    {L d : ℕ} (hL : a.length ≤ L) (hd : fl.length ≤ d) :
    DetB (prim.zRemC n fl a) (remV n fl a) (L * (d * prim.zU E))
      ((2 * d + 1) * (E + 1) + 2 + prim.zW E) := by
  have hit := DetB.iterate_mem (step := prim.zRemPass n fl) (fun x r => remPassV n fl x r)
    (fun _ r => Red3 n r ∧ r.length ≤ fl.length) L (d * prim.zU E)
    ((2 * d + 1) * (E + 1) + 2 + prim.zW E) (fun x => 0 ≤ x ∧ x < 3 ^ n)
    (fun j x r hx hj hI => by
      have hxr : Red3 n (x :: r) := by
        intro z hz; simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hx
        · exact hI.1 z hz
      refine ⟨⟨red3_remPassV hfl hI.1 hx, (remPassV_spec n fl x r hI.2).1⟩,
        (d + 1) * (E + 1) + 1 + prim.zW E, ?_, ?_⟩
      · unfold zRemPass remPassV
        split_ifs with h
        · have ht : (r.getLastD 0).natAbs ≤ 3 ^ n := by
            rcases r.eq_nil_or_concat with h0 | ⟨r', y, rfl⟩
            · simp [h0]
            · rw [show (r'.concat y).getLastD 0 = y by simp]
              exact red3_le hI.1 (by simp)
          have hdl : Red3 n (x :: r).dropLast := fun z hz => hxr z (List.mem_of_mem_dropLast hz)
          exact detB_flZipC (n := d) (fun u hu v hv => prim.detB_subMulMod3C_and_fits hE ht
            (red3_le hdl hu) (red3_le hfl hv)) ⟨by simp; omega, hd⟩
        · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      · have hbits := bits_list_fits (red3_fits hE hI.1)
        have h4 : r.length * (E + 1) ≤ d * (E + 1) := Nat.mul_le_mul_right _ (by omega)
        nlinarith)
    a.reverse 0 [] (fun x hx => ha x (List.mem_reverse.1 hx)) (by simp; omega)
    ⟨fun _ h => by simp at h, by simp⟩
  refine hit.mono ?_ le_rfl
  simp only [List.length_reverse]
  exact Nat.mul_le_mul_right _ hL

end Primitives

end IntegerFactorization
