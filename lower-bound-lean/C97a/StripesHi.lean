module

public import C97a.StripesHi0
public import C97a.StripesHi1
public import C97a.StripesHi2
public import C97a.StripesHi3
import C97a.SiMarchDefs


@[expose] public section

open Real Finset

namespace ErdosC97a

def hiMidsArr : Array (Array (Array Int)) := #[hiMidsRow_0, hiMidsRow_1, hiMidsRow_2, hiMidsRow_3, hiMidsRow_4, hiMidsRow_5, hiMidsRow_6, hiMidsRow_7, hiMidsRow_8, hiMidsRow_9, hiMidsRow_10, hiMidsRow_11, hiMidsRow_12, hiMidsRow_13, hiMidsRow_14, hiMidsRow_15, hiMidsRow_16, hiMidsRow_17, hiMidsRow_18, hiMidsRow_19, hiMidsRow_20, hiMidsRow_21, hiMidsRow_22, hiMidsRow_23, hiMidsRow_24, hiMidsRow_25, hiMidsRow_26, hiMidsRow_27, hiMidsRow_28, hiMidsRow_29, hiMidsRow_30, hiMidsRow_31]
def hiRadsArr : Array (Array Int) := #[hiRadsRow_0, hiRadsRow_1, hiRadsRow_2, hiRadsRow_3, hiRadsRow_4, hiRadsRow_5, hiRadsRow_6, hiRadsRow_7, hiRadsRow_8, hiRadsRow_9, hiRadsRow_10, hiRadsRow_11, hiRadsRow_12, hiRadsRow_13, hiRadsRow_14, hiRadsRow_15, hiRadsRow_16, hiRadsRow_17, hiRadsRow_18, hiRadsRow_19, hiRadsRow_20, hiRadsRow_21, hiRadsRow_22, hiRadsRow_23, hiRadsRow_24, hiRadsRow_25, hiRadsRow_26, hiRadsRow_27, hiRadsRow_28, hiRadsRow_29, hiRadsRow_30, hiRadsRow_31]

private lemma hiCheckAll (s n : ℕ) (hs : s < 32) (hn : n ≤ 12) :
    checkStripeFast S48 kap48LoArr e64_48 p2_4096_48 s n 10 54
      ((hiMidsArr.getD s #[]).getD n #[]) ((hiRadsArr.getD s #[]).getD n 0) = true := by
  match s with
  | 0 => exact hiCheck_s_0 n hn
  | 1 => exact hiCheck_s_1 n hn
  | 2 => exact hiCheck_s_2 n hn
  | 3 => exact hiCheck_s_3 n hn
  | 4 => exact hiCheck_s_4 n hn
  | 5 => exact hiCheck_s_5 n hn
  | 6 => exact hiCheck_s_6 n hn
  | 7 => exact hiCheck_s_7 n hn
  | 8 => exact hiCheck_s_8 n hn
  | 9 => exact hiCheck_s_9 n hn
  | 10 => exact hiCheck_s_10 n hn
  | 11 => exact hiCheck_s_11 n hn
  | 12 => exact hiCheck_s_12 n hn
  | 13 => exact hiCheck_s_13 n hn
  | 14 => exact hiCheck_s_14 n hn
  | 15 => exact hiCheck_s_15 n hn
  | 16 => exact hiCheck_s_16 n hn
  | 17 => exact hiCheck_s_17 n hn
  | 18 => exact hiCheck_s_18 n hn
  | 19 => exact hiCheck_s_19 n hn
  | 20 => exact hiCheck_s_20 n hn
  | 21 => exact hiCheck_s_21 n hn
  | 22 => exact hiCheck_s_22 n hn
  | 23 => exact hiCheck_s_23 n hn
  | 24 => exact hiCheck_s_24 n hn
  | 25 => exact hiCheck_s_25 n hn
  | 26 => exact hiCheck_s_26 n hn
  | 27 => exact hiCheck_s_27 n hn
  | 28 => exact hiCheck_s_28 n hn
  | 29 => exact hiCheck_s_29 n hn
  | 30 => exact hiCheck_s_30 n hn
  | 31 => exact hiCheck_s_31 n hn
  | s + 32 => omega

theorem hiStripe_mem (s : ℕ) (hs : s < 32) (n : ℕ) (hn : n ≤ 12) (idx : ℕ) (hidx : idx < 54) :
    let M := 10 + idx
    let c_m : ℝ := ((2 * (32 * M + s) + 1 : ℕ) : ℝ) / 64
    let mid := ((hiMidsArr.getD s #[]).getD n #[]).getD idx 0
    let rad := (hiRadsArr.getD s #[]).getD n 0
    DIv.Mem S48
      (∑ k ∈ Finset.Icc 64 1536,
        gridKapReal k * ((k : ℝ) / 2048) ^ n *
          Real.cos (2 * Real.pi * c_m * ((k : ℝ) / 64) + (n : ℝ) * (Real.pi / 2)))
      ⟨mid - rad, mid + rad⟩ :=
  mem_of_checkStripeFast S48_pos kap48_mem e64_48_mem s n 10 54 (by omega)
    (p2_4096_48_mem s hs) (hiCheckAll s n hs hn) idx hidx

end ErdosC97a
