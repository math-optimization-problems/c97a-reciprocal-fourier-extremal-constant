module

public import C97a.CertLoCore
import C97a.CertLo9

@[expose] public section

namespace ErdosC97a

lemma loBlock_5 : checkLoBlock4 5 = true := by decide +kernel
lemma loBlock_6 : checkLoBlock4 6 = true := by decide +kernel
lemma loBlock_7 : checkLoBlock4 7 = true := by decide +kernel
lemma loBlock_8 : checkLoBlock4 8 = true := by decide +kernel
lemma loBlock_9 : checkLoBlock4 9 = true := by decide +kernel

end ErdosC97a
