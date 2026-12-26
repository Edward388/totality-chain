/-
  T330 piece 2868. found/Pnp2868 -- cell 3, step C2b-0: staged computation with an arbitrary fuel bound.
  Owf187.CompR fixes the fuel to a polynomial pe c |z|; the ACC0-SAT decision (lib/acc AccSatD.satDec) runs for
  2^{n'} poly steps. CompRT T R is CompR with fuel T |z| for a monotone T (MonoT). A polynomial stage is a stage of
  fuel pe c (rt_of_R), a stage of larger fuel is a stage (rt_mono), and stages compose with fuel
  T1 n + T2 (T1 n + n) (rt_comp), as in Owf187.compR_comp.
    * MonoT, CompRT, rt_of_R, rt_mono, rt_comp, mono_pe, mono_comp.
  CIC dependence: none.
-/
import found.Owf187
namespace Found.Pnp2868
set_option autoImplicit false
open Found.Pnp3 (PE pe pe_mono)
open Found.Owf125 (frun frun_len)
open Found.Owf139 (frun_app frun_le)

def MonoT (T : Nat -> Nat) : Prop := forall a b, a <= b -> T a <= T b

/-- R is computed by one stage list within fuel T |z|. -/
def CompRT (T : Nat -> Nat) (R : List Bool -> List Bool -> Prop) : Prop :=
  Exists fun Fs : List (List Found.Pnp20.Ins) => forall z y, R z y -> frun Fs (T z.length) z = some y

theorem rt_of_R (R : List Bool -> List Bool -> Prop) (h : Found.Owf187.CompR R) :
    Exists fun c : PE => CompRT (pe c) R :=
  match h with
  | ⟨Fs, c, hF⟩ => ⟨c, Fs, hF⟩

theorem rt_mono (T T' : Nat -> Nat) (R : List Bool -> List Bool -> Prop) (h : CompRT T R) (hT : forall n, T n <= T' n) :
    CompRT T' R :=
  match h with
  | ⟨Fs, hF⟩ => ⟨Fs, fun z y hzy => frun_le Fs _ _ z y (hF z y hzy) (hT z.length)⟩

theorem mono_pe (c : PE) : MonoT (pe c) := fun a b h => pe_mono a b h c

/-- **Stages compose; the fuel adds.** -/
theorem rt_comp (T1 T2 : Nat -> Nat) (R S : List Bool -> List Bool -> Prop) (m2 : MonoT T2)
    (hR : CompRT T1 R) (hS : CompRT T2 S) :
    CompRT (fun n => T1 n + T2 (T1 n + n)) (fun z w => Exists fun y => R z y /\ S y w) :=
  match hR, hS with
  | ⟨Fs, hF⟩, ⟨Hs, hH⟩ => ⟨Fs ++ Hs, fun z w hzw => by
    have ⟨y, hy⟩ := hzw
    show frun (Fs ++ Hs) (T1 z.length + T2 (T1 z.length + z.length)) z = some w
    have h1 : frun Fs (T1 z.length + T2 (T1 z.length + z.length)) z = some y :=
      frun_le Fs _ _ z y (hF z y hy.1) (Nat.le_add_right _ _)
    rw [frun_app Fs Hs _ z y h1]
    have hl : y.length <= T1 z.length + z.length := frun_len Fs _ z y (hF z y hy.1)
    exact frun_le Hs _ _ y w (hH y w hy.2) (Nat.le_trans (m2 _ _ hl) (Nat.le_add_left _ _))⟩

theorem mono_comp (T1 T2 : Nat -> Nat) (m1 : MonoT T1) (m2 : MonoT T2) : MonoT (fun n => T1 n + T2 (T1 n + n)) :=
  fun a b h => Nat.add_le_add (m1 a b h) (m2 _ _ (Nat.add_le_add (m1 a b h) h))

end Found.Pnp2868

#print axioms Found.Pnp2868.rt_of_R
#print axioms Found.Pnp2868.rt_mono
#print axioms Found.Pnp2868.mono_pe
#print axioms Found.Pnp2868.rt_comp
#print axioms Found.Pnp2868.mono_comp
