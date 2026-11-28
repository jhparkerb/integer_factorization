import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Sec6.DescentLawWhile
import IntegerFactorization.Sec6.DescentLawUtil
import IntegerFactorization.Sec6.DescentLawUnifDist

/-!
# `tdFactor` (8): the divide-and-test loop

`tdFactorS`: `clear 0; t := 2; while 1 < n do (if t ∣ n then push t; n := n / t else t := t + 1)`.
State `(n, t, L)`, invariant `L ++ pfl(n) = pfl(N₀)`, all primes of `n` are `≥ t`, variant `2n − t`.
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

/-- Prime factors as integers. -/
def pfZ (m : ℕ) : List ℤ := m.primeFactorsList.map (Nat.cast : ℕ → ℤ)

theorem map_cast_eq (L : List ℕ) : (L.map fun p => (p : ℤ)) = L.map (Nat.cast : ℕ → ℤ) := by
  induction L with
  | nil => simp
  | cons a L ih => simp_all

theorem pfZ_eq (m : ℕ) : (m.primeFactorsList.map fun p => (p : ℤ)) = pfZ m :=
  map_cast_eq _

theorem pfl_cons {n t : ℕ} (hn : n ≠ 0) (ht2 : 2 ≤ t) (htd : t ∣ n)
    (hp : ∀ p ∈ n.primeFactorsList, t ≤ p) :
    n.primeFactorsList = t :: (n / t).primeFactorsList := by
  have hq : t.minFac ∈ n.primeFactorsList :=
    (Nat.mem_primeFactorsList hn).2 ⟨Nat.minFac_prime (by omega),
      (Nat.minFac_dvd t).trans htd⟩
  have hle := hp _ hq
  have hle2 : t.minFac ≤ t := Nat.minFac_le (by omega)
  have htp : t.Prime := by
    have : t.minFac = t := le_antisymm hle2 hle
    rw [← this]; exact Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ := htd
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn hm
  have hdiv : n / t = m := by rw [hm]; exact Nat.mul_div_cancel_left _ (by omega)
  rw [hdiv]
  have hperm := Nat.perm_primeFactorsList_mul (a := t) (b := m) (by omega) hm0
  rw [← hm, Nat.primeFactorsList_prime htp] at hperm
  refine hperm.eq_of_pairwise' (r := (· ≤ ·)) ((Nat.primeFactorsList_sorted n).pairwise) ?_
  rw [List.pairwise_cons]
  refine ⟨fun b hb => hp b ?_, (Nat.primeFactorsList_sorted m).pairwise⟩
  rw [Nat.mem_primeFactorsList hn]
  rw [Nat.mem_primeFactorsList hm0] at hb
  exact ⟨hb.1, hb.2.trans ⟨t, by rw [hm, mul_comm]⟩⟩

/-- State `(n, t, L)`. -/
abbrev TdSt := ℕ × ℕ × List ℤ

def tdfFr (a : TdSt) : Frame := ⟨[(a.1 : ℤ), (a.2.1 : ℤ)], [a.2.2]⟩

def tdfGuard : Expr := .lt (.const 1) (.var 0)

def tdfBody : Stmt :=
  .ite (.eq (.mod (.var 0) (.var 1)) (.const 0))
    (.seq (.push 0 (.var 1)) (.assign 0 (.div (.var 0) (.var 1))))
    (.assign 1 (.add (.var 1) (.const 1)))

def tdfNext (a : TdSt) : TdSt :=
  if a.2.1 ∣ a.1 then (a.1 / a.2.1, a.2.1, a.2.2 ++ [(a.2.1 : ℤ)]) else (a.1, a.2.1 + 1, a.2.2)

theorem tdfGuard_ne (a : TdSt) : evalE (tdfFr a) tdfGuard ≠ 0 ↔ 1 < a.1 := by
  simp [tdfGuard, evalE, tdfFr, Frame.getSc]

theorem lawEx_tdfBody (procs : List Stmt) (a : TdSt) :
    LawEx procs tdfBody (tdfFr a) (fun o => o.fr) ((Dist.pure (tdfNext a)).map tdfFr) := by
  obtain ⟨n, t, L⟩ := a
  unfold tdfBody
  refine lawEx_ite frameProj_fr ?_
  by_cases h : t ∣ n
  · have hm : (n : ℤ) % (t : ℤ) = 0 := Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.2 h)
    have hc : evalE (tdfFr (n, t, L)) (.eq (.mod (.var 0) (.var 1)) (.const 0)) ≠ 0 := by
      simp [evalE, tdfFr, Frame.getSc, hm]
    rw [ite_eq_left hc]
    refine lawEx_seq_dl frameProj_fr (lawEx_push procs 0 (.var 1) _) ?_
    have := lawEx_assign procs 0 (.div (.var 0) (.var 1))
      ((tdfFr (n, t, L)).setAr 0 ((tdfFr (n, t, L)).getAr 0 ++ [evalE (tdfFr (n, t, L)) (.var 1)]))
    simp only [tdfNext, ite_eq_left h, Dist.map_pure]
    convert this using 2
    simp [evalE, tdfFr, Frame.getSc, Frame.setSc, Frame.setAr, Frame.getAr, setPad,
      Int.natCast_div]
  · have hm : ¬ (n : ℤ) % (t : ℤ) = 0 := fun h' =>
      h (Int.natCast_dvd_natCast.1 (Int.dvd_of_emod_eq_zero h'))
    have hc : ¬ evalE (tdfFr (n, t, L)) (.eq (.mod (.var 0) (.var 1)) (.const 0)) ≠ 0 := by
      simp [evalE, tdfFr, Frame.getSc, hm]
    rw [ite_eq_right hc]
    have := lawEx_assign procs 1 (.add (.var 1) (.const 1)) (tdfFr (n, t, L))
    simp only [tdfNext, ite_eq_right h, Dist.map_pure]
    convert this using 2
    simp [evalE, tdfFr, Frame.getSc, Frame.setSc, setPad]

/-- Invariant. -/
def TdInv (N0 : ℕ) (a : TdSt) : Prop :=
  1 ≤ a.1 ∧ 2 ≤ a.2.1 ∧ a.1 ≤ N0 ∧ a.2.1 ≤ max 2 N0 ∧ a.2.2 ++ pfZ a.1 = pfZ N0 ∧
    ∀ p ∈ a.1.primeFactorsList, a.2.1 ≤ p

def tdfVar (a : TdSt) : ℕ := 2 * a.1 - a.2.1

theorem tdInv_t_le {N0 : ℕ} {a : TdSt} (h : TdInv N0 a) (hn : 1 < a.1) : a.2.1 ≤ a.1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hq : a.1.minFac ∈ a.1.primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  exact (h6 _ hq).trans (Nat.minFac_le (by omega))

theorem tdInv_next {N0 : ℕ} {a : TdSt} (h : TdInv N0 a) (hn : 1 < a.1) :
    TdInv N0 (tdfNext a) ∧ tdfVar (tdfNext a) < tdfVar a := by
  have hle := tdInv_t_le h hn
  obtain ⟨n, t, L⟩ := a
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 hle hn
  unfold tdfNext
  by_cases hd : t ∣ n
  · simp only [ite_eq_left hd, TdInv, tdfVar]
    have hcons := pfl_cons (by omega) h2 hd h6
    obtain ⟨m, hm⟩ := hd
    have hm0 : 0 < m := by rcases Nat.eq_zero_or_pos m with rfl | h; · simp at hm; omega
                           · exact h
    have hdiv : n / t = m := by rw [hm]; exact Nat.mul_div_cancel_left _ (by omega)
    rw [hdiv] at hcons ⊢
    have h2m : 2 * m ≤ n := by rw [hm]; nlinarith
    refine ⟨⟨hm0, h2, by omega, h4, ?_, fun p hp => h6 p ?_⟩, by omega⟩
    · rw [← h5]
      simp only [pfZ, hcons, List.map_cons, List.append_assoc, List.singleton_append]
    · rw [hcons]; exact List.mem_cons_of_mem _ hp
  · simp only [ite_eq_right hd, TdInv, tdfVar]
    have htn : t < n := lt_of_le_of_ne hle (fun e => hd (e ▸ dvd_refl _))
    refine ⟨⟨h1, by omega, h3, by omega, h5, fun p hp => ?_⟩, by omega⟩
    have := h6 p hp
    have hpn := ((Nat.mem_primeFactorsList (by omega)).1 hp).2
    have : t ≠ p := fun e => hd (e ▸ hpn)
    omega

theorem pfZ_one : pfZ 1 = [] := by simp [pfZ]

/-- The result of running `k` more steps. -/
def tdfFin : ℕ → TdSt → TdSt
  | 0, a => a
  | k + 1, a => if 1 < a.1 then tdfFin k (tdfNext a) else a

theorem iter_tdfNext :
    ∀ (k : ℕ) (a : TdSt),
      Dist.iter (fun a => Dist.pure (tdfNext a)) (fun a => evalE (tdfFr a) tdfGuard ≠ 0) k a =
        Dist.pure (tdfFin k a) := by
  intro k
  induction k with
  | zero => intro a; simp [tdfFin]
  | succ k ih =>
    intro a
    by_cases ha : 1 < a.1
    · rw [Dist.iter_succ_of_cont (step := fun a => Dist.pure (tdfNext a)) (a := a)
        (cont := fun a => evalE (tdfFr a) tdfGuard ≠ 0) ((tdfGuard_ne a).2 ha), Dist.pure_bind_eq,
        ih]
      simp [tdfFin, ha]
    · rw [Dist.iter_of_not_cont (step := fun a => Dist.pure (tdfNext a)) (a := a)
        (cont := fun a => evalE (tdfFr a) tdfGuard ≠ 0) (fun h => ha ((tdfGuard_ne a).1 h))]
      simp [tdfFin, ha]

theorem tdfFin_spec {N0 : ℕ} :
    ∀ (k : ℕ) (a : TdSt), TdInv N0 a → tdfVar a ≤ k → TdInv N0 (tdfFin k a) ∧
      (tdfFin k a).1 = 1 := by
  intro k
  induction k with
  | zero =>
    intro a h hv
    have : ¬ 1 < a.1 := fun hn => by
      have := tdInv_t_le h hn
      simp only [tdfVar] at hv; omega
    simp only [tdfFin]
    exact ⟨h, by have := h.1; omega⟩
  | succ k ih =>
    intro a h hv
    by_cases ha : 1 < a.1
    · simp only [tdfFin, ha, ite_true]
      obtain ⟨h', hlt⟩ := tdInv_next h ha
      exact ih _ h' (by omega)
    · simp only [tdfFin, ha, ite_false]
      exact ⟨h, by have := h.1; omega⟩

theorem lawEx_tdfLoop (procs : List Stmt) (N0 : ℕ) :
    ∀ (k : ℕ) (a : TdSt), (TdInv N0 a ∧ tdfVar a ≤ k) →
      LawEx procs (.while tdfGuard tdfBody) (tdfFr a) (fun o => o.fr)
        ((Dist.iter (fun a => Dist.pure (tdfNext a))
          (fun a => evalE (tdfFr a) tdfGuard ≠ 0) k a).map tdfFr) := by
  refine lawEx_while_fin tdfFr (fun a => Dist.pure (tdfNext a))
    (fun k a => TdInv N0 a ∧ tdfVar a ≤ k) ?_ ?_ ?_ ?_
  · have hL : {L : List ℤ | L <+: pfZ N0}.Finite :=
      (Finset.finite_toSet (pfZ N0).inits.toFinset).subset fun L hL => by
        simpa [List.mem_inits] using hL
    refine ((Set.finite_Icc 0 N0).prod ((Set.finite_Icc 0 (max 2 N0)).prod hL)).subset ?_
    rintro a ⟨k, ⟨h1, h2, h3, h4, h5, h6⟩, -⟩
    exact ⟨⟨Nat.zero_le _, h3⟩, ⟨Nat.zero_le _, h4⟩, ⟨_, h5⟩⟩
  · intro a ⟨h, hv⟩
    by_contra hne
    have hn := (tdfGuard_ne a).1 hne
    have := tdInv_t_le h hn
    simp only [tdfVar] at hv
    omega
  · intro a _ _
    exact lawEx_tdfBody procs a
  · intro k a ⟨h, hv⟩ hc
    have hn := (tdfGuard_ne a).1 hc
    obtain ⟨h', hlt⟩ := tdInv_next h hn
    exact Dist.all_pure ⟨h', by omega⟩

theorem lawEx_tdFactorMain (procs : List Stmt) (n : ℕ) (hn : 1 ≤ n) :
    LawEx procs FP.tdFactorS ⟨[(n : ℤ)], []⟩ (fun o => o.fr.getAr 0)
      (Dist.pure (pfZ n)) := by
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  have hI : TdInv n ((n, 2, []) : TdSt) := by
    refine ⟨hn, le_rfl, le_rfl, le_max_left _ _, by simp, ?_⟩
    exact fun p hp => ((Nat.mem_primeFactorsList (by omega)).1 hp).1.two_le
  have hv : tdfVar ((n, 2, []) : TdSt) ≤ tdfVar ((n, 2, []) : TdSt) := le_rfl
  have key := (lawEx_tdfLoop procs n _ _ ⟨hI, hv⟩).map (fun f => f.getAr 0)
  rw [iter_tdfNext, Dist.map_pure] at key
  obtain ⟨hI', hn1⟩ := tdfFin_spec (N0 := n) _ _ hI hv
  have hL : (tdfFin (tdfVar ((n, 2, []) : TdSt)) (n, 2, [])).2.2 = pfZ n := by
    obtain ⟨-, -, -, -, h5, -⟩ := hI'
    rw [hn1, pfZ_one] at h5
    simpa using h5
  have hfr1 : (⟨[(n : ℤ)], []⟩ : Frame).setAr 0 [] = ⟨[(n : ℤ)], [[]]⟩ := by
    simp [Frame.setAr, setPad]
  have hfr2 : (⟨[(n : ℤ)], [[]]⟩ : Frame).setSc 1 (evalE ⟨[(n : ℤ)], [[]]⟩ (.const 2)) =
      tdfFr ((n, 2, []) : TdSt) := by
    simp [evalE, Frame.setSc, setPad, tdfFr]
  simp only [FP.tdFactorS, FP.seqs]
  have hc := lawEx_clear procs 0 (⟨[(n : ℤ)], []⟩ : Frame)
  rw [hfr1] at hc
  refine lawEx_seq_dl hproj hc ?_
  refine lawEx_assign_seq hproj hfr2 ?_
  have key2 : LawEx procs (.while tdfGuard tdfBody) (tdfFr ((n, 2, []) : TdSt))
      (fun o => o.fr.getAr 0) (Dist.pure (pfZ n)) := by
    rw [← hL]
    simpa [tdfFr, Frame.getAr] using key
  exact key2

end IntegerFactorization
