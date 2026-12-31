/-
  T330 piece 3320. found/Pnp3320 -- H67 route (i), MagU piece U3c-6c-1: the good seed family fits the seed cutter.
  The seeds of the live chain (Pnp2829.approx_oneUL) have kk words in round m, each of length m (l L + 1) + m. With
  K1 = l L + 2 these lengths are m K1 (len_K, allW_K), so seedsB of Pnp3314 over the bits encSd g (R + 1) selects
  g m in round m (sel_encB), every word of round m is at least m (l L + 1) long and there are at least R + 1 seeds
  (seed_fit): the hypotheses hsel, hgl and hMg of good_final (Pnp3298).
    * len_K, allW_K, seed_fit.
  CIC dependence: none.
-/
import found.Pnp3314
namespace Found.Pnp3320
set_option autoImplicit false

theorem len_K (m x : Nat) : m * (x + 1) + m = m * (x + 2) := by
  show m * (x + 1) + m = m * (x + 1) + m
  rfl

theorem allW_K (m x : Nat) (T : List (List Bool)) (h : forall z, List.Mem z T -> z.length = m * (x + 1) + m) :
    Found.Pnp1653.AllW (m * (x + 2)) T := by
  induction T with
  | nil => exact True.intro
  | cons v T ih =>
    exact ⟨(h v (.head _)).trans (len_K m x), ih (fun z hz => h z (.tail _ hz))⟩

/-- **the chosen seed words, written as seed bits, are cut back exactly by seedsB.** With K1 = l w + 2 the word
lengths m (l w + 1) + m of approx_oneK are m K1, so seedsB over encSd g (R + 1) selects g m in round m, and every word
of round m is at least m (l w + 1) long. -/
theorem seed_fit (l w kk R : Nat) (g : Nat -> List (List Bool))
    (hgl : forall m, m < R + 1 -> forall z, List.Mem z (g m) -> z.length = m * (l * w + 1) + m)
    (hgk : forall m, m < R + 1 -> (g m).length = kk) :
    (forall m, m < R + 1 -> Found.Pnp3160.selS (Found.Pnp3314.seedsB (kk * (R * (l * w + 2))) (kk * (l * w + 2))
        (R * (l * w + 2)) (l * w + 2) kk (R + 1) (Found.Pnp3312.encSd g (R + 1)) []) m = Found.Pnp614.cList (fun x => x) (g m)) /\
    (forall m, m < R + 1 -> forall z, List.Mem z (g m) -> m * (l * w + 1) <= z.length) /\
    R + 1 <= (Found.Pnp3314.seedsB (kk * (R * (l * w + 2))) (kk * (l * w + 2)) (R * (l * w + 2)) (l * w + 2) kk (R + 1)
        (Found.Pnp3312.encSd g (R + 1)) []).length := by
  have hg : forall m, m < R + 1 -> (g m).length = kk /\ Found.Pnp1653.AllW (m * (l * w + 2)) (g m) :=
    fun m hm => ⟨hgk m hm, allW_K m (l * w) (g m) (hgl m hm)⟩
  refine ⟨fun m hm => Found.Pnp3314.sel_encB (l * w + 2) kk R g hg m hm,
    fun m hm z hz => (hgl m hm z hz) ▸ Nat.le_add_right _ _, ?_⟩
  rw [Found.Pnp3314.len_seedsB]
  exact Nat.le_add_right _ _

end Found.Pnp3320

#print axioms Found.Pnp3320.len_K
#print axioms Found.Pnp3320.allW_K
#print axioms Found.Pnp3320.seed_fit
