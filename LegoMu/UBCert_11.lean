module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_11 : checkGFRangeFast 792 864 = true := by decide +kernel
lemma gp_shard_11 : checkGPRangeFast 748 816 = true := by decide +kernel

end LegoMu.UBCert
