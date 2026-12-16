module

public import C97a.CertLoCore
import C97a.CertLo8

@[expose] public section

namespace ErdosC97a

lemma loBlock_0 : checkLoBlock4 0 = true := by decide +kernel
lemma loBlock_1 : checkLoBlock4 1 = true := by decide +kernel
lemma loBlock_2 : checkLoBlock4 2 = true := by decide +kernel
lemma loBlock_3 : checkLoBlock4 3 = true := by decide +kernel
lemma loBlock_4 : checkLoBlock4 4 = true := by decide +kernel

end ErdosC97a
