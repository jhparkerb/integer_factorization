import IntegerFactorization.Sec6.LeafSpecs
import IntegerFactorization.Model.Compile.Basic

/-!
# Injectivity of the output encoding on positive words (program-semantics work, Sec. 6)

`encodeOut o = encodeFactorization N` forces `o = FP.facWord N` (all entries of `facWord N` are
positive), used by `factorPosP_lawSpec` (Sec6/DescentLawProg.lean).
-/

namespace IntegerFactorization

open Model

theorem bits_of_ne_zero {n : ℕ} (hn : n ≠ 0) : n.bits = n.bodd :: n.div2.bits := by
  have h := Nat.bit_bodd_div2 n
  conv_lhs => rw [← h]
  refine Nat.bits_append_bit _ _ fun h0 => ?_
  by_contra hb
  have hb' : n.bodd = false := by simpa using hb
  rw [h0, hb'] at h
  exact hn (by simpa [Nat.bit] using h.symm)

theorem bits_injective : Function.Injective Nat.bits := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h
    by_cases hn : n = 0
    · subst hn
      by_contra hm
      rw [Nat.zero_bits, bits_of_ne_zero (Ne.symm hm)] at h
      exact absurd h (by simp)
    · by_cases hm : m = 0
      · subst hm
        rw [Nat.zero_bits, bits_of_ne_zero hn] at h
        exact absurd h (by simp)
      · rw [bits_of_ne_zero hn, bits_of_ne_zero hm] at h
        obtain ⟨h1, h2⟩ := List.cons.inj h
        have hlt : n.div2 < n := by
          rw [Nat.div2_val]; omega
        have := ih _ hlt h2
        have e1 := Nat.bit_bodd_div2 n
        have e2 := Nat.bit_bodd_div2 m
        rw [← e1, ← e2, h1, this]

theorem encodeNat_injective : Function.Injective encodeNat := by
  intro a b h
  unfold encodeNat at h
  have hf : Function.Injective (fun x : Bool => if x then OutSym.one else OutSym.zero) := by
    intro x y hxy; cases x <;> cases y <;> simp_all
  have h2 := List.map_injective_iff.2 hf h
  exact bits_injective (List.reverse_injective h2)

theorem encodeNat_ne_sep {n : ℕ} : OutSym.sep ∉ encodeNat n := by
  unfold encodeNat
  simp only [List.mem_map, List.mem_reverse]
  rintro ⟨b, -, hb⟩
  cases b <;> simp at hb

theorem append_sep_inj {x y r r' : List OutSym} (hx : OutSym.sep ∉ x) (hy : OutSym.sep ∉ y)
    (h : x ++ OutSym.sep :: r = y ++ OutSym.sep :: r') : x = y ∧ r = r' := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simpa using h
    | cons b y => simp at h; exact absurd (by simp [h.1]) hy
  | cons a x ih =>
    cases y with
    | nil => simp at h; exact absurd (by simp [h.1]) hx
    | cons b y =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨e1, e2⟩ := ih (fun h => hx (List.mem_cons_of_mem _ h))
        (fun h => hy (List.mem_cons_of_mem _ h)) h2
      exact ⟨by rw [e1], e2⟩

/-- `encodeOut` is injective against a word of positive entries. -/
theorem encodeOut_inj_pos : ∀ {l o : List ℤ}, (∀ z ∈ l, 0 < z) → encodeOut o = encodeOut l →
    o = l
  | [], o, _, h => by
    cases o with
    | nil => rfl
    | cons b o => simp [encodeOut] at h
  | a :: l, o, hl, h => by
    cases o with
    | nil => simp [encodeOut] at h
    | cons b o =>
      have ha := hl a List.mem_cons_self
      simp only [encodeOut, List.map_cons, List.flatten_cons, List.append_assoc,
        List.singleton_append] at h
      obtain ⟨e1, e2⟩ := append_sep_inj encodeNat_ne_sep encodeNat_ne_sep h
      have hb : b.toNat = a.toNat := encodeNat_injective e1
      have hba : b = a := by omega
      subst hba
      have := encodeOut_inj_pos (fun z hz => hl z (List.mem_cons_of_mem _ hz)) e2
      rw [this]

end IntegerFactorization
