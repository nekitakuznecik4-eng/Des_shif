#define _POSIX_C_SOURCE 200809L

#include <dirent.h>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define DES_BLOCK_SIZE 8
#define MAGIC_LEN 8
#define HEADER_SIZE 40

#define CONTAINER_SINGLE_FILE 0U
#define CONTAINER_TREE_BUNDLE 1U

static const char FILE_MAGIC[MAGIC_LEN] = {'D', 'E', 'S', 'F', '0', '0', '0', '1'};
static const char BUNDLE_MAGIC[8]   = {'D', 'E', 'S', 'A', '0', '0', '0', '1'};

typedef struct {
    uint64_t round_keys[16];
} DES_KeySchedule;

typedef enum {
    DES_MODE_ECB = 0,
    DES_MODE_CBC = 1
} DES_Mode;

/* Бинарный заголовок файла-контейнера (big-endian):
 * [0..7]   8 байт: "DESF0001"
 * [8]      1 байт: режим (0 = ECB, 1 = CBC)
 * [9]      1 байт: тип контейнера (0 = одиночный файл, 1 = набор/дерево файлов)
 * [10..15] 6 байт: резерв (0)
 * [16..23] 8 байт: исходный размер открытого потока (uint64_t, big-endian)
 * [24..31] 8 байт: IV (uint64_t, big-endian)
 * [32..39] 8 байт: соль KDF (uint64_t, big-endian)
 */

/* ================= Таблицы DES (FIPS PUB 46) ================= */

static const uint8_t IP[64] = {
    58, 50, 42, 34, 26, 18, 10, 2,
    60, 52, 44, 36, 28, 20, 12, 4,
    62, 54, 46, 38, 30, 22, 14, 6,
    64, 56, 48, 40, 32, 24, 16, 8,
    57, 49, 41, 33, 25, 17, 9,  1,
    59, 51, 43, 35, 27, 19, 11, 3,
    61, 53, 45, 37, 29, 21, 13, 5,
    63, 55, 47, 39, 31, 23, 15, 7
};

static const uint8_t IP_INV[64] = {
    40, 8, 48, 16, 56, 24, 64, 32,
    39, 7, 47, 15, 55, 23, 63, 31,
    38, 6, 46, 14, 54, 22, 62, 30,
    37, 5, 45, 13, 53, 21, 61, 29,
    36, 4, 44, 12, 52, 20, 60, 28,
    35, 3, 43, 11, 51, 19, 59, 27,
    34, 2, 42, 10, 50, 18, 58, 26,
    33, 1, 41, 9,  49, 17, 57, 25
};

static const uint8_t E_TABLE[48] = {
    32, 1,  2,  3,  4,  5,
    4,  5,  6,  7,  8,  9,
    8,  9, 10, 11, 12, 13,
    12, 13, 14, 15, 16, 17,
    16, 17, 18, 19, 20, 21,
    20, 21, 22, 23, 24, 25,
    24, 25, 26, 27, 28, 29,
    28, 29, 30, 31, 32, 1
};

static const uint8_t P_TABLE[32] = {
    16, 7,  20, 21, 29, 12, 28, 17,
    1,  15, 23, 26, 5,  18, 31, 10,
    2,  8,  24, 14, 32, 27, 3,  9,
    19, 13, 30, 6,  22, 11, 4,  25
};

static const uint8_t PC1[56] = {
    57, 49, 41, 33, 25, 17, 9,
    1,  58, 50, 42, 34, 26, 18,
    10, 2,  59, 51, 43, 35, 27,
    19, 11, 3,  60, 52, 44, 36,
    63, 55, 47, 39, 31, 23, 15,
    7,  62, 54, 46, 38, 30, 22,
    14, 6,  61, 53, 45, 37, 29,
    21, 13, 5,  28, 20, 12, 4
};

static const uint8_t PC2[48] = {
    14, 17, 11, 24, 1,  5,
    3,  28, 15, 6,  21, 10,
    23, 19, 12, 4,  26, 8,
    16, 7,  27, 20, 13, 2,
    41, 52, 31, 37, 47, 55,
    30, 40, 51, 45, 33, 48,
    44, 49, 39, 56, 34, 53,
    46, 42, 50, 36, 29, 32
};

static const uint8_t SHIFTS[16] = {
    1, 1, 2, 2, 2, 2, 2, 2,
    1, 2, 2, 2, 2, 2, 2, 1
};

static const uint8_t S_BOX[8][4][16] = {
    {
        {14, 4, 13, 1, 2, 15, 11, 8, 3, 10, 6, 12, 5, 9, 0, 7},
        {0, 15, 7, 4, 14, 2, 13, 1, 10, 6, 12, 11, 9, 5, 3, 8},
        {4, 1, 14, 8, 13, 6, 2, 11, 15, 12, 9, 7, 3, 10, 5, 0},
        {15, 12, 8, 2, 4, 9, 1, 7, 5, 11, 3, 14, 10, 0, 6, 13}
    },
    {
        {15, 1, 8, 14, 6, 11, 3, 4, 9, 7, 2, 13, 12, 0, 5, 10},
        {3, 13, 4, 7, 15, 2, 8, 14, 12, 0, 1, 10, 6, 9, 11, 5},
        {0, 14, 7, 11, 10, 4, 13, 1, 5, 8, 12, 6, 9, 3, 2, 15},
        {13, 8, 10, 1, 3, 15, 4, 2, 11, 6, 7, 12, 0, 5, 14, 9}
    },
    {
        {10, 0, 9, 14, 6, 3, 15, 5, 1, 13, 12, 7, 11, 4, 2, 8},
        {13, 7, 0, 9, 3, 4, 6, 10, 2, 8, 5, 14, 12, 11, 15, 1},
        {13, 6, 4, 9, 8, 15, 3, 0, 11, 1, 2, 12, 5, 10, 14, 7},
        {1, 10, 13, 0, 6, 9, 8, 7, 4, 15, 14, 3, 11, 5, 2, 12}
    },
    {
        {7, 13, 14, 3, 0, 6, 9, 10, 1, 2, 8, 5, 11, 12, 4, 15},
        {13, 8, 11, 5, 6, 15, 0, 3, 4, 7, 2, 12, 1, 10, 14, 9},
        {10, 6, 9, 0, 12, 11, 7, 13, 15, 1, 3, 14, 5, 2, 8, 4},
        {3, 15, 0, 6, 10, 1, 13, 8, 9, 4, 5, 11, 12, 7, 2, 14}
    },
    {
        {2, 12, 4, 1, 7, 10, 11, 6, 8, 5, 3, 15, 13, 0, 14, 9},
        {14, 11, 2, 12, 4, 7, 13, 1, 5, 0, 15, 10, 3, 9, 8, 6},
        {4, 2, 1, 11, 10, 13, 7, 8, 15, 9, 12, 5, 6, 3, 0, 14},
        {11, 8, 12, 7, 1, 14, 2, 13, 6, 15, 0, 9, 10, 4, 5, 3}
    },
    {
        {12, 1, 10, 15, 9, 2, 6, 8, 0, 13, 3, 4, 14, 7, 5, 11},
        {10, 15, 4, 2, 7, 12, 9, 5, 6, 1, 13, 14, 0, 11, 3, 8},
        {9, 14, 15, 5, 2, 8, 12, 3, 7, 0, 4, 10, 1, 13, 11, 6},
        {4, 3, 2, 12, 9, 5, 15, 10, 11, 14, 1, 7, 6, 0, 8, 13}
    },
    {
        {4, 11, 2, 14, 15, 0, 8, 13, 3, 12, 9, 7, 5, 10, 6, 1},
        {13, 0, 11, 7, 4, 9, 1, 10, 14, 3, 5, 12, 2, 15, 8, 6},
        {1, 4, 11, 13, 12, 3, 7, 14, 10, 15, 6, 8, 0, 5, 9, 2},
        {6, 11, 13, 8, 1, 4, 10, 7, 9, 5, 0, 15, 14, 2, 3, 12}
    },
    {
        {13, 2, 8, 4, 6, 15, 11, 1, 10, 9, 3, 14, 5, 0, 12, 7},
        {1, 15, 13, 8, 10, 3, 7, 4, 12, 5, 6, 11, 0, 14, 9, 2},
        {7, 11, 4, 1, 9, 12, 14, 2, 0, 6, 10, 13, 15, 3, 5, 8},
        {2, 1, 14, 7, 4, 10, 8, 13, 15, 12, 9, 0, 3, 5, 6, 11}
    }
};

/* ================= Вспомогательные функции ================= */

static uint64_t bytes_to_u64_be(const uint8_t buf[8]) {
    return ((uint64_t)buf[0] << 56) |
           ((uint64_t)buf[1] << 48) |
           ((uint64_t)buf[2] << 40) |
           ((uint64_t)buf[3] << 32) |
           ((uint64_t)buf[4] << 24) |
           ((uint64_t)buf[5] << 16) |
           ((uint64_t)buf[6] <<  8) |
           ((uint64_t)buf[7]);
}

static void u64_to_bytes_be(uint64_t val, uint8_t buf[8]) {
    buf[0] = (uint8_t)((val >> 56) & 0xFFU);
    buf[1] = (uint8_t)((val >> 48) & 0xFFU);
    buf[2] = (uint8_t)((val >> 40) & 0xFFU);
    buf[3] = (uint8_t)((val >> 32) & 0xFFU);
    buf[4] = (uint8_t)((val >> 24) & 0xFFU);
    buf[5] = (uint8_t)((val >> 16) & 0xFFU);
    buf[6] = (uint8_t)((val >>  8) & 0xFFU);
    buf[7] = (uint8_t)( val        & 0xFFU);
}

static void u32_to_bytes_be(uint32_t val, uint8_t buf[4]) {
    buf[0] = (uint8_t)((val >> 24) & 0xFFU);
    buf[1] = (uint8_t)((val >> 16) & 0xFFU);
    buf[2] = (uint8_t)((val >>  8) & 0xFFU);
    buf[3] = (uint8_t)( val        & 0xFFU);
}

static uint32_t bytes_to_u32_be(const uint8_t buf[4]) {
    return ((uint32_t)buf[0] << 24) |
           ((uint32_t)buf[1] << 16) |
           ((uint32_t)buf[2] <<  8) |
           ((uint32_t)buf[3]);
}

static double elapsed_seconds(const struct timespec *start, const struct timespec *end) {
    return (double)(end->tv_sec - start->tv_sec) +
           (double)(end->tv_nsec - start->tv_nsec) / 1e9;
}

static uint64_t rotl64(uint64_t x, int n) {
    n &= 63;
    if (n == 0) return x;
    return (x << n) | (x >> (64 - n));
}

static uint32_t rotl28(uint32_t val, int shift) {
    val &= 0x0FFFFFFFUL;
    return ((val << shift) | (val >> (28 - shift))) & 0x0FFFFFFFUL;
}

static uint64_t permute(uint64_t input, const uint8_t *table, int in_len, int out_len) {
    uint64_t output = 0;
    for (int j = 0; j < out_len; ++j) {
        int pos = table[j];
        uint64_t bit = (input >> (in_len - pos)) & 1ULL;
        output |= (bit << (out_len - 1 - j));
    }
    return output;
}

static uint64_t random_u64(void) {
    uint8_t rnd[8] = {0};
    FILE *urand = fopen("/dev/urandom", "rb");
    if (urand) {
        size_t got = fread(rnd, 1, sizeof(rnd), urand);
        fclose(urand);
        if (got == sizeof(rnd)) {
            return bytes_to_u64_be(rnd);
        }
    }
    static int seeded = 0;
    if (!seeded) {
        srand((unsigned int)time(NULL) ^ (unsigned int)(uintptr_t)&seeded);
        seeded = 1;
    }
    uint64_t out = 0;
    for (int i = 0; i < 8; ++i) {
        out = (out << 8) | (uint8_t)(rand() & 0xFF);
    }
    return out;
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return 10 + (c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (c - 'A');
    return -1;
}

static int parse_hex_u64(const char *s, uint64_t *out) {
    if (!s || strlen(s) != 16) return 0;
    uint64_t val = 0;
    for (int i = 0; i < 16; ++i) {
        int hv = hex_val(s[i]);
        if (hv < 0) return 0;
        val = (val << 4) | (uint64_t)hv;
    }
    *out = val;
    return 1;
}

static uint64_t derive_key_from_password(const char *password, uint64_t salt, int iterations) {
    uint64_t state = 0x9E3779B97F4A7C15ULL ^ salt;
    size_t plen = password ? strlen(password) : 0;

    if (iterations < 1) iterations = 1;

    for (int iter = 0; iter < iterations; ++iter) {
        state ^= (uint64_t)(iter + 1) * 0xBF58476D1CE4E5B9ULL;
        for (size_t i = 0; i < plen; ++i) {
            uint8_t b = (uint8_t)password[i];
            state ^= ((uint64_t)b + 0x9E3779B9ULL) << ((i * 7) % 56);
            state = rotl64(state, 13 + (int)(b % 19));
            state *= 0xD1B54A32D192ED03ULL;
        }
        state ^= (state >> 30);
        state *= 0xBF58476D1CE4E5B9ULL;
        state ^= (state >> 27);
        state *= 0x94D049BB133111EBULL;
        state ^= (state >> 31);
    }
    return state;
}

/* ================= Ядро DES ================= */

void des_key_schedule_init(DES_KeySchedule *ks, uint64_t key64) {
    uint64_t key56 = permute(key64, PC1, 64, 56);
    uint32_t c = (uint32_t)((key56 >> 28) & 0x0FFFFFFFUL);
    uint32_t d = (uint32_t)(key56 & 0x0FFFFFFFUL);

    for (int i = 0; i < 16; ++i) {
        c = rotl28(c, SHIFTS[i]);
        d = rotl28(d, SHIFTS[i]);
        uint64_t cd56 = ((uint64_t)c << 28) | (uint64_t)d;
        ks->round_keys[i] = permute(cd56, PC2, 56, 48);
    }
}

static uint32_t feistel_f(uint32_t r32, uint64_t k48) {
    uint64_t expanded = permute((uint64_t)r32, E_TABLE, 32, 48);
    uint64_t xored = expanded ^ (k48 & 0x0000FFFFFFFFFFFFULL);
    uint32_t s_out = 0;

    for (int s = 0; s < 8; ++s) {
        uint8_t b6 = (uint8_t)((xored >> (42 - 6 * s)) & 0x3FU);
        int row = ((b6 & 0x20U) >> 4) | (b6 & 0x01U);
        int col = (b6 >> 1) & 0x0FU;
        uint32_t val4 = S_BOX[s][row][col] & 0x0FU;
        s_out |= (val4 << (28 - 4 * s));
    }
    return (uint32_t)permute((uint64_t)s_out, P_TABLE, 32, 32);
}

uint64_t des_process_block(uint64_t block64, const DES_KeySchedule *ks, int decrypt) {
    uint64_t ip_block = permute(block64, IP, 64, 64);
    uint32_t l = (uint32_t)((ip_block >> 32) & 0xFFFFFFFFUL);
    uint32_t r = (uint32_t)(ip_block & 0xFFFFFFFFUL);

    for (int i = 0; i < 16; ++i) {
        uint64_t rk = decrypt ? ks->round_keys[15 - i] : ks->round_keys[i];
        uint32_t next_l = r;
        uint32_t next_r = l ^ feistel_f(r, rk);
        l = next_l;
        r = next_r;
    }

    uint64_t pre_output = ((uint64_t)r << 32) | (uint64_t)l;
    return permute(pre_output, IP_INV, 64, 64);
}

/* ================= Дополнение PKCS#7 и буферные режимы ECB / CBC ================= */

size_t pkcs7_pad(const uint8_t *input, size_t input_len, uint8_t **padded_out) {
    size_t pad_len = DES_BLOCK_SIZE - (input_len % DES_BLOCK_SIZE);
    size_t total_len = input_len + pad_len;
    uint8_t *buf = (uint8_t *)malloc(total_len);
    if (!buf) return 0;

    if (input_len > 0 && input != NULL) {
        memcpy(buf, input, input_len);
    }
    memset(buf + input_len, (int)pad_len, pad_len);
    *padded_out = buf;
    return total_len;
}

int pkcs7_unpad(const uint8_t *data, size_t data_len, size_t *out_len) {
    if (data_len == 0 || (data_len % DES_BLOCK_SIZE) != 0) return -1;
    uint8_t pad_val = data[data_len - 1];
    if (pad_val == 0 || pad_val > DES_BLOCK_SIZE) return -1;

    for (size_t i = data_len - pad_val; i < data_len; ++i) {
        if (data[i] != pad_val) return -1;
    }
    *out_len = data_len - pad_val;
    return 0;
}

int des_encrypt_buffer(const uint8_t *plaintext, size_t pt_len,
                       uint64_t key64, DES_Mode mode, uint64_t iv64,
                       uint8_t **ciphertext_out, size_t *ct_len_out) {
    uint8_t *padded = NULL;
    size_t padded_len = pkcs7_pad(plaintext, pt_len, &padded);
    if (padded_len == 0) {
        return -1;
    }

    uint8_t *ct = (uint8_t *)malloc(padded_len);
    if (!ct) {
        free(padded);
        return -1;
    }

    DES_KeySchedule ks;
    des_key_schedule_init(&ks, key64);

    uint64_t prev_ct = iv64;
    for (size_t offset = 0; offset < padded_len; offset += DES_BLOCK_SIZE) {
        uint64_t block = bytes_to_u64_be(padded + offset);
        if (mode == DES_MODE_CBC) {
            block ^= prev_ct;
        }
        uint64_t enc_block = des_process_block(block, &ks, 0);
        u64_to_bytes_be(enc_block, ct + offset);
        prev_ct = enc_block;
    }

    free(padded);
    *ciphertext_out = ct;
    *ct_len_out = padded_len;
    return 0;
}

int des_decrypt_buffer(const uint8_t *ciphertext, size_t ct_len,
                       uint64_t key64, DES_Mode mode, uint64_t iv64,
                       uint8_t **plaintext_out, size_t *pt_len_out) {
    if (ct_len == 0 || (ct_len % DES_BLOCK_SIZE) != 0) {
        return -1;
    }

    uint8_t *decrypted = (uint8_t *)malloc(ct_len);
    if (!decrypted) {
        return -1;
    }

    DES_KeySchedule ks;
    des_key_schedule_init(&ks, key64);

    uint64_t prev_ct = iv64;
    for (size_t offset = 0; offset < ct_len; offset += DES_BLOCK_SIZE) {
        uint64_t ct_block = bytes_to_u64_be(ciphertext + offset);
        uint64_t dec_block = des_process_block(ct_block, &ks, 1);
        if (mode == DES_MODE_CBC) {
            dec_block ^= prev_ct;
            prev_ct = ct_block;
        }
        u64_to_bytes_be(dec_block, decrypted + offset);
    }

    size_t real_len = 0;
    if (pkcs7_unpad(decrypted, ct_len, &real_len) != 0) {
        free(decrypted);
        return -1;
    }

    *plaintext_out = decrypted;
    *pt_len_out = real_len;
    return 0;
}

/* ================= Упаковка и распаковка набора/дерева файлов ================= */

static char *strip_trailing_slashes(const char *path) {
    size_t len = strlen(path);
    while (len > 1 && path[len - 1] == '/') {
        --len;
    }
    char *res = (char *)malloc(len + 1);
    if (!res) return NULL;
    memcpy(res, path, len);
    res[len] = '\0';
    return res;
}

static const char *base_name_of(const char *clean_path) {
    const char *slash = strrchr(clean_path, '/');
    return slash ? (slash + 1) : clean_path;
}

/* Запись одной записи в поток:
 * [0]      1 байт: 'D' (директория) или 'F' (файл)
 * [1..4]   4 байта: mode_t (младшие 32 бита, big-endian)
 * [5..12]  8 байт: размер файла (uint64_t, big-endian; 0 для директории)
 * [13..16] 4 байта: длина относительного пути (uint32_t, big-endian)
 * [..]     rel_path
 * [..]     содержимое файла (если 'F')
 */
static int bundle_write_entry(FILE *out, char kind, uint32_t mode,
                              uint64_t file_size, const char *rel_path,
                              const char *disk_path) {
    uint32_t path_len = (uint32_t)strlen(rel_path);
    uint8_t meta[17];
    meta[0] = (uint8_t)kind;
    u32_to_bytes_be(mode, meta + 1);
    u64_to_bytes_be(kind == 'F' ? file_size : 0ULL, meta + 5);
    u32_to_bytes_be(path_len, meta + 13);

    if (fwrite(meta, 1, sizeof(meta), out) != sizeof(meta)) return -1;
    if (path_len > 0 && fwrite(rel_path, 1, path_len, out) != path_len) return -1;

    if (kind == 'F' && file_size > 0) {
        FILE *in = fopen(disk_path, "rb");
        if (!in) {
            perror(disk_path);
            return -1;
        }
        uint8_t buf[4096];
        uint64_t rem = file_size;
        while (rem > 0) {
            size_t chunk = sizeof(buf);
            if (rem < chunk) chunk = (size_t)rem;
            size_t n = fread(buf, 1, chunk, in);
            if (n != chunk) {
                fclose(in);
                return -1;
            }
            if (fwrite(buf, 1, n, out) != n) {
                fclose(in);
                return -1;
            }
            rem -= n;
        }
        fclose(in);
    }
    return 0;
}

static int bundle_walk_recursive(FILE *out, const char *disk_path, const char *rel_path,
                                 size_t *file_count, size_t *dir_count) {
    struct stat st;
    if (lstat(disk_path, &st) != 0) {
        perror(disk_path);
        return -1;
    }

    if (S_ISDIR(st.st_mode)) {
        if (bundle_write_entry(out, 'D', (uint32_t)(st.st_mode & 07777U),
                               0, rel_path, disk_path) != 0) {
            return -1;
        }
        (*dir_count)++;

        DIR *dir = opendir(disk_path);
        if (!dir) {
            perror(disk_path);
            return -1;
        }
        struct dirent *ent;
        while ((ent = readdir(dir)) != NULL) {
            if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) {
                continue;
            }
            size_t dlen = strlen(disk_path);
            size_t rlen = strlen(rel_path);
            size_t nlen = strlen(ent->d_name);

            char *next_disk = (char *)malloc(dlen + 1 + nlen + 1);
            char *next_rel  = (char *)malloc(rlen + 1 + nlen + 1);
            if (!next_disk || !next_rel) {
                free(next_disk);
                free(next_rel);
                closedir(dir);
                return -1;
            }
            snprintf(next_disk, dlen + 1 + nlen + 1, "%s/%s", disk_path, ent->d_name);
            snprintf(next_rel,  rlen + 1 + nlen + 1, "%s/%s", rel_path,  ent->d_name);

            int rc = bundle_walk_recursive(out, next_disk, next_rel, file_count, dir_count);
            free(next_disk);
            free(next_rel);
            if (rc != 0) {
                closedir(dir);
                return -1;
            }
        }
        closedir(dir);
        return 0;
    }

    if (S_ISREG(st.st_mode)) {
        if (bundle_write_entry(out, 'F', (uint32_t)(st.st_mode & 07777U),
                               (uint64_t)st.st_size, rel_path, disk_path) != 0) {
            return -1;
        }
        (*file_count)++;
        return 0;
    }

    fprintf(stderr, "Пропущен неподдерживаемый объект: %s\n", disk_path);
    return 0;
}

static int build_bundle_stream(int input_count, char **inputs, FILE *bundle_out,
                               uint64_t *bundle_size_out,
                               size_t *file_count, size_t *dir_count) {
    *file_count = 0;
    *dir_count = 0;

    if (fwrite(BUNDLE_MAGIC, 1, sizeof(BUNDLE_MAGIC), bundle_out) != sizeof(BUNDLE_MAGIC)) {
        return -1;
    }

    for (int i = 0; i < input_count; ++i) {
        char *clean = strip_trailing_slashes(inputs[i]);
        if (!clean) return -1;
        const char *base = base_name_of(clean);

        int rc = bundle_walk_recursive(bundle_out, clean, base, file_count, dir_count);
        free(clean);
        if (rc != 0) return -1;
    }

    if (fflush(bundle_out) != 0) return -1;
    long sz = ftell(bundle_out);
    if (sz < 0) return -1;
    *bundle_size_out = (uint64_t)sz;
    return 0;
}

static int ensure_parent_dirs(const char *full_path) {
    char *copy = strdup(full_path);
    if (!copy) return -1;

    for (char *p = copy + 1; *p; ++p) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(copy, 0755) != 0 && errno != EEXIST) {
                perror(copy);
                free(copy);
                return -1;
            }
            *p = '/';
        }
    }
    free(copy);
    return 0;
}

static int unpack_bundle_file(const char *bundle_path, const char *out_dir) {
    FILE *in = fopen(bundle_path, "rb");
    if (!in) {
        perror("Ошибка открытия временного архива");
        return -1;
    }

    if (fseek(in, 0, SEEK_END) != 0) {
        fclose(in);
        return -1;
    }
    long end_pos = ftell(in);
    if (end_pos < 0) {
        fclose(in);
        return -1;
    }
    uint64_t total_size = (uint64_t)end_pos;
    rewind(in);

    uint8_t magic[8];
    if (total_size < sizeof(magic) || fread(magic, 1, sizeof(magic), in) != sizeof(magic) ||
        memcmp(magic, BUNDLE_MAGIC, sizeof(magic)) != 0) {
        fprintf(stderr, "Неверный заголовок потока набора/дерева файлов.\n");
        fclose(in);
        return -1;
    }

    if (mkdir(out_dir, 0755) != 0 && errno != EEXIST) {
        perror(out_dir);
        fclose(in);
        return -1;
    }

    uint64_t pos = sizeof(magic);
    while (pos < total_size) {
        if (total_size - pos < 17) {
            fprintf(stderr, "Повреждённая запись в контейнере файлов.\n");
            fclose(in);
            return -1;
        }
        uint8_t meta[17];
        if (fread(meta, 1, sizeof(meta), in) != sizeof(meta)) {
            fclose(in);
            return -1;
        }
        char kind = (char)meta[0];
        uint32_t mode = bytes_to_u32_be(meta + 1);
        uint64_t fsize = bytes_to_u64_be(meta + 5);
        uint32_t plen = bytes_to_u32_be(meta + 13);
        pos += sizeof(meta);

        if (total_size - pos < plen) {
            fprintf(stderr, "Повреждённый путь в контейнере файлов.\n");
            fclose(in);
            return -1;
        }
        char *rel = (char *)malloc((size_t)plen + 1);
        if (!rel) {
            fclose(in);
            return -1;
        }
        if (plen > 0 && fread(rel, 1, plen, in) != plen) {
            free(rel);
            fclose(in);
            return -1;
        }
        rel[plen] = '\0';
        pos += plen;

        /* Защита от выхода за пределы целевого каталога */
        if (strstr(rel, "..") != NULL || rel[0] == '/') {
            fprintf(stderr, "Недопустимый относительный путь: %s\n", rel);
            free(rel);
            fclose(in);
            return -1;
        }

        size_t dlen = strlen(out_dir);
        char *target = (char *)malloc(dlen + 1 + plen + 1);
        if (!target) {
            free(rel);
            fclose(in);
            return -1;
        }
        snprintf(target, dlen + 1 + plen + 1, "%s/%s", out_dir, rel);
        free(rel);

        if (ensure_parent_dirs(target) != 0) {
            free(target);
            fclose(in);
            return -1;
        }

        if (kind == 'D') {
            if (mkdir(target, (mode_t)(mode ? mode : 0755)) != 0 && errno != EEXIST) {
                perror(target);
                free(target);
                fclose(in);
                return -1;
            }
        } else if (kind == 'F') {
            if (total_size - pos < fsize) {
                fprintf(stderr, "Недостаточно данных для файла: %s\n", target);
                free(target);
                fclose(in);
                return -1;
            }
            FILE *fout = fopen(target, "wb");
            if (!fout) {
                perror(target);
                free(target);
                fclose(in);
                return -1;
            }
            uint8_t buf[4096];
            uint64_t rem = fsize;
            while (rem > 0) {
                size_t chunk = sizeof(buf);
                if (rem < chunk) chunk = (size_t)rem;
                size_t n = fread(buf, 1, chunk, in);
                if (n != chunk || fwrite(buf, 1, n, fout) != n) {
                    fclose(fout);
                    free(target);
                    fclose(in);
                    return -1;
                }
                rem -= n;
            }
            fclose(fout);
            if (mode != 0) {
                chmod(target, (mode_t)mode);
            }
            pos += fsize;
        } else {
            fprintf(stderr, "Неизвестный тип записи: %c\n", kind);
            free(target);
            fclose(in);
            return -1;
        }

        free(target);
    }

    fclose(in);
    return 0;
}

/* ================= Потоковое шифрование/расшифрование с замером скорости ================= */

static void write_header(uint8_t hdr[HEADER_SIZE], DES_Mode mode, uint8_t ctype,
                         uint64_t orig_size, uint64_t iv, uint64_t salt) {
    memset(hdr, 0, HEADER_SIZE);
    memcpy(hdr, FILE_MAGIC, MAGIC_LEN);
    hdr[8] = (uint8_t)(mode == DES_MODE_CBC ? 1 : 0);
    hdr[9] = ctype;
    u64_to_bytes_be(orig_size, hdr + 16);
    u64_to_bytes_be(iv, hdr + 24);
    u64_to_bytes_be(salt, hdr + 32);
}

static int read_header(const uint8_t hdr[HEADER_SIZE], DES_Mode *mode, uint8_t *ctype,
                       uint64_t *orig_size, uint64_t *iv, uint64_t *salt) {
    if (memcmp(hdr, FILE_MAGIC, MAGIC_LEN) != 0) return -1;
    if (hdr[8] > 1 || hdr[9] > 1) return -1;
    *mode = (hdr[8] == 1) ? DES_MODE_CBC : DES_MODE_ECB;
    *ctype = hdr[9];
    *orig_size = bytes_to_u64_be(hdr + 16);
    *iv = bytes_to_u64_be(hdr + 24);
    *salt = bytes_to_u64_be(hdr + 32);
    return 0;
}

static int encrypt_stream_to_file(FILE *fin, uint64_t orig_size, const char *out_path,
                                  const char *key_input, DES_Mode mode, uint8_t ctype,
                                  double *crypto_sec_out) {
    rewind(fin);

    uint64_t key64 = 0;
    uint64_t salt = 0;
    if (!parse_hex_u64(key_input, &key64)) {
        salt = random_u64();
        key64 = derive_key_from_password(key_input, salt, 10000);
    }

    uint64_t iv = (mode == DES_MODE_CBC) ? random_u64() : 0ULL;

    FILE *fout = fopen(out_path, "wb");
    if (!fout) {
        perror("Ошибка открытия выходного файла");
        return -1;
    }

    uint8_t hdr[HEADER_SIZE];
    write_header(hdr, mode, ctype, orig_size, iv, salt);
    if (fwrite(hdr, 1, HEADER_SIZE, fout) != HEADER_SIZE) {
        fclose(fout);
        return -1;
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    DES_KeySchedule ks;
    des_key_schedule_init(&ks, key64);

    uint64_t prev_ct = iv;
    uint8_t chunk[4096];
    uint64_t processed = 0;

    while (1) {
        size_t n = fread(chunk, 1, sizeof(chunk), fin);
        if (n < sizeof(chunk) && ferror(fin)) {
            fclose(fout);
            return -1;
        }
        processed += n;
        int is_last = (processed == orig_size);

        uint8_t *work_buf = chunk;
        size_t work_len = n;
        uint8_t *padded = NULL;

        if (is_last) {
            work_len = pkcs7_pad(chunk, n, &padded);
            if (work_len == 0) {
                fclose(fout);
                return -1;
            }
            work_buf = padded;
        }

        for (size_t off = 0; off < work_len; off += DES_BLOCK_SIZE) {
            uint64_t block = bytes_to_u64_be(work_buf + off);
            if (mode == DES_MODE_CBC) {
                block ^= prev_ct;
            }
            uint64_t enc = des_process_block(block, &ks, 0);
            prev_ct = enc;

            uint8_t out_blk[DES_BLOCK_SIZE];
            u64_to_bytes_be(enc, out_blk);
            if (fwrite(out_blk, 1, DES_BLOCK_SIZE, fout) != DES_BLOCK_SIZE) {
                free(padded);
                fclose(fout);
                return -1;
            }
        }

        free(padded);
        if (is_last) break;
    }

    if (fflush(fout) != 0) {
        fclose(fout);
        return -1;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    *crypto_sec_out = elapsed_seconds(&t0, &t1);

    fclose(fout);
    return 0;
}

static int decrypt_file_to_stream(const char *in_path, FILE *fout,
                                  const char *key_input, DES_Mode *mode_out,
                                  uint8_t *ctype_out, uint64_t *orig_size_out,
                                  double *crypto_sec_out) {
    FILE *fin = fopen(in_path, "rb");
    if (!fin) {
        perror("Ошибка открытия зашифрованного файла");
        return -1;
    }

    uint8_t hdr[HEADER_SIZE];
    if (fread(hdr, 1, HEADER_SIZE, fin) != HEADER_SIZE) {
        fprintf(stderr, "Ошибка чтения заголовка файла.\n");
        fclose(fin);
        return -1;
    }

    DES_Mode mode;
    uint8_t ctype = 0;
    uint64_t orig_size = 0, iv = 0, salt = 0;
    if (read_header(hdr, &mode, &ctype, &orig_size, &iv, &salt) != 0) {
        fprintf(stderr, "Неверный формат или повреждённый заголовок файла.\n");
        fclose(fin);
        return -1;
    }

    uint64_t key64 = 0;
    if (!parse_hex_u64(key_input, &key64)) {
        key64 = derive_key_from_password(key_input, salt, 10000);
    }

    if (fseek(fin, 0, SEEK_END) != 0) {
        fclose(fin);
        return -1;
    }
    long total_end = ftell(fin);
    if (total_end < (long)HEADER_SIZE) {
        fclose(fin);
        return -1;
    }
    uint64_t ct_total = (uint64_t)total_end - HEADER_SIZE;
    if (ct_total == 0 || (ct_total % DES_BLOCK_SIZE) != 0) {
        fprintf(stderr, "Некорректная длина шифротекста.\n");
        fclose(fin);
        return -1;
    }
    if (fseek(fin, HEADER_SIZE, SEEK_SET) != 0) {
        fclose(fin);
        return -1;
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    DES_KeySchedule ks;
    des_key_schedule_init(&ks, key64);

    uint64_t prev_ct = iv;
    uint8_t chunk[4096];
    uint64_t ct_read = 0;
    uint64_t written_total = 0;

    while (ct_read < ct_total) {
        size_t to_read = sizeof(chunk);
        if (ct_total - ct_read < to_read) {
            to_read = (size_t)(ct_total - ct_read);
        }
        size_t n = fread(chunk, 1, to_read, fin);
        if (n != to_read) {
            fclose(fin);
            return -1;
        }
        ct_read += n;
        int is_last = (ct_read == ct_total);

        uint8_t dec_buf[4096];
        for (size_t off = 0; off < n; off += DES_BLOCK_SIZE) {
            uint64_t ct_blk = bytes_to_u64_be(chunk + off);
            uint64_t dec_blk = des_process_block(ct_blk, &ks, 1);
            if (mode == DES_MODE_CBC) {
                dec_blk ^= prev_ct;
                prev_ct = ct_blk;
            }
            u64_to_bytes_be(dec_blk, dec_buf + off);
        }

        size_t write_len = n;
        if (is_last) {
            size_t unpadded_len = 0;
            if (pkcs7_unpad(dec_buf, n, &unpadded_len) != 0) {
                fprintf(stderr, "Ошибка снятия дополнения PKCS#7 (возможно, неверный ключ).\n");
                fclose(fin);
                return -1;
            }
            write_len = unpadded_len;
        }

        if (write_len > 0 && fwrite(dec_buf, 1, write_len, fout) != write_len) {
            fclose(fin);
            return -1;
        }
        written_total += write_len;
    }

    if (fflush(fout) != 0) {
        fclose(fin);
        return -1;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    *crypto_sec_out = elapsed_seconds(&t0, &t1);

    fclose(fin);

    if (written_total != orig_size) {
        fprintf(stderr, "Предупреждение: восстановленный размер (%llu) не совпадает с заголовком (%llu).\n",
                (unsigned long long)written_total, (unsigned long long)orig_size);
    }

    *mode_out = mode;
    *ctype_out = ctype;
    *orig_size_out = orig_size;
    return 0;
}

static void print_speed_report(const char *op_name, uint64_t data_bytes, double sec) {
    double mb = (double)data_bytes / (1024.0 * 1024.0);
    double speed = (sec > 0.0) ? (mb / sec) : 0.0;
    printf("[Замер скорости | %s] Размер: %llu байт (%.3f МБ), время: %.6f с (%.2f мс), скорость: %.2f МБ/с\n",
           op_name,
           (unsigned long long)data_bytes,
           mb,
           sec,
           sec * 1000.0,
           speed);
}

/* ================= Высокоуровневые операции шифрования/расшифрования ================= */

static int run_encrypt_inputs(int input_count, char **inputs, const char *out_path,
                              const char *key_input, DES_Mode mode) {
    struct stat st0;
    if (input_count == 1 && lstat(inputs[0], &st0) == 0 && S_ISREG(st0.st_mode)) {
        FILE *fin = fopen(inputs[0], "rb");
        if (!fin) {
            perror("Ошибка открытия входного файла");
            return -1;
        }
        double sec = 0.0;
        int rc = encrypt_stream_to_file(fin, (uint64_t)st0.st_size, out_path,
                                        key_input, mode, CONTAINER_SINGLE_FILE, &sec);
        fclose(fin);
        if (rc == 0) {
            printf("Файл зашифрован (%s) -> %s\n",
                   mode == DES_MODE_CBC ? "CBC" : "ECB", out_path);
            print_speed_report("Шифрование", (uint64_t)st0.st_size, sec);
        }
        return rc;
    }

    FILE *tmp = tmpfile();
    if (!tmp) {
        perror("Ошибка создания временного потока");
        return -1;
    }
    uint64_t bundle_size = 0;
    size_t files = 0, dirs = 0;
    if (build_bundle_stream(input_count, inputs, tmp, &bundle_size, &files, &dirs) != 0) {
        fclose(tmp);
        return -1;
    }

    double sec = 0.0;
    int rc = encrypt_stream_to_file(tmp, bundle_size, out_path,
                                    key_input, mode, CONTAINER_TREE_BUNDLE, &sec);
    fclose(tmp);
    if (rc == 0) {
        printf("Набор/дерево (%zu файлов, %zu каталогов) зашифровано (%s) -> %s\n",
               files, dirs, mode == DES_MODE_CBC ? "CBC" : "ECB", out_path);
        print_speed_report("Шифрование потока", bundle_size, sec);
    }
    return rc;
}

static int run_decrypt_to_target(const char *in_path, const char *target_path,
                                 const char *key_input) {
    uint8_t hdr[HEADER_SIZE];
    FILE *probe = fopen(in_path, "rb");
    if (!probe) {
        perror("Ошибка открытия зашифрованного файла");
        return -1;
    }
    if (fread(hdr, 1, sizeof(hdr), probe) != sizeof(hdr)) {
        fclose(probe);
        return -1;
    }
    fclose(probe);

    DES_Mode mode;
    uint8_t ctype = 0;
    uint64_t orig_size = 0, iv = 0, salt = 0;
    if (read_header(hdr, &mode, &ctype, &orig_size, &iv, &salt) != 0) {
        fprintf(stderr, "Неверный заголовок контейнера.\n");
        return -1;
    }

    if (ctype == CONTAINER_SINGLE_FILE) {
        FILE *fout = fopen(target_path, "wb");
        if (!fout) {
            perror("Ошибка создания выходного файла");
            return -1;
        }
        double sec = 0.0;
        int rc = decrypt_file_to_stream(in_path, fout, key_input,
                                        &mode, &ctype, &orig_size, &sec);
        fclose(fout);
        if (rc == 0) {
            printf("Файл расшифрован (%s) -> %s\n",
                   mode == DES_MODE_CBC ? "CBC" : "ECB", target_path);
            print_speed_report("Расшифрование", orig_size, sec);
        }
        return rc;
    }

    FILE *tmp = tmpfile();
    if (!tmp) {
        perror("Ошибка создания временного потока");
        return -1;
    }
    double sec = 0.0;
    if (decrypt_file_to_stream(in_path, tmp, key_input,
                               &mode, &ctype, &orig_size, &sec) != 0) {
        fclose(tmp);
        return -1;
    }
    rewind(tmp);

    char tmp_bundle_path[] = "/tmp/des_bundle_XXXXXX";
    int fd = mkstemp(tmp_bundle_path);
    if (fd < 0) {
        perror("mkstemp");
        fclose(tmp);
        return -1;
    }
    FILE *bfile = fdopen(fd, "wb");
    if (!bfile) {
        close(fd);
        unlink(tmp_bundle_path);
        fclose(tmp);
        return -1;
    }

    uint8_t buf[4096];
    size_t n;
    while ((n = fread(buf, 1, sizeof(buf), tmp)) > 0) {
        if (fwrite(buf, 1, n, bfile) != n) {
            fclose(bfile);
            unlink(tmp_bundle_path);
            fclose(tmp);
            return -1;
        }
    }
    fclose(bfile);
    fclose(tmp);

    int urc = unpack_bundle_file(tmp_bundle_path, target_path);
    unlink(tmp_bundle_path);

    if (urc == 0) {
        printf("Набор/дерево файлов расшифровано и распаковано (%s) -> %s\n",
               mode == DES_MODE_CBC ? "CBC" : "ECB", target_path);
        print_speed_report("Расшифрование потока", orig_size, sec);
    }
    return urc;
}

/* ================= Контрольный тест NIST ================= */

static int run_nist_test(void) {
    uint64_t nist_key = 0x133457799BBCDFF1ULL;
    uint64_t nist_pt  = 0x0123456789ABCDEFULL;
    uint64_t nist_exp = 0x85E813540F0AB405ULL;

    DES_KeySchedule ks;
    des_key_schedule_init(&ks, nist_key);
    uint64_t enc = des_process_block(nist_pt, &ks, 0);
    uint64_t dec = des_process_block(enc, &ks, 1);

    printf("--- Эталонный тест NIST ---\n");
    printf("Открытый блок:   0x%016llX\n", (unsigned long long)nist_pt);
    printf("Ключ:            0x%016llX\n", (unsigned long long)nist_key);
    printf("K1:              0x%016llX\n", (unsigned long long)ks.round_keys[0]);
    printf("K16:             0x%016llX\n", (unsigned long long)ks.round_keys[15]);
    printf("Получен шифр:    0x%016llX\n", (unsigned long long)enc);
    printf("Эталон шифра:    0x%016llX\n", (unsigned long long)nist_exp);
    printf("Обратный блок:   0x%016llX\n", (unsigned long long)dec);

    int ok = (enc == nist_exp && dec == nist_pt);
    printf("Статус:          %s\n", ok ? "УСПЕШНО" : "ОШИБКА");
    return ok ? 0 : 1;
}

/* ================= Исследование лавинного эффекта и сравнение режимов ECB / CBC ================= */

static int hamming_distance_u64(uint64_t a, uint64_t b) {
    uint64_t diff = a ^ b;
    int count = 0;
    while (diff != 0ULL) {
        count += (int)(diff & 1ULL);
        diff >>= 1;
    }
    return count;
}

static void print_hex_line(const char *label, const uint8_t *buf, size_t len) {
    printf("%-28s", label);
    for (size_t i = 0; i < len; ++i) {
        printf("%02X", buf[i]);
        if ((i + 1) % 8 == 0 && (i + 1) < len) {
            printf(" ");
        }
    }
    printf("\n");
}

static void run_avalanche_study(void) {
    uint64_t base_pt  = 0x0123456789ABCDEFULL;
    uint64_t base_key = 0x133457799BBCDFF1ULL;

    DES_KeySchedule base_ks;
    des_key_schedule_init(&base_ks, base_key);
    uint64_t base_ct = des_process_block(base_pt, &base_ks, 0);

    int sum_pt_flip = 0;
    int min_pt_flip = 64;
    int max_pt_flip = 0;

    for (int bit = 0; bit < 64; ++bit) {
        uint64_t mod_pt = base_pt ^ (1ULL << bit);
        uint64_t mod_ct = des_process_block(mod_pt, &base_ks, 0);
        int dist = hamming_distance_u64(base_ct, mod_ct);
        sum_pt_flip += dist;
        if (dist < min_pt_flip) min_pt_flip = dist;
        if (dist > max_pt_flip) max_pt_flip = dist;
    }

    int sum_key_flip = 0;
    int min_key_flip = 64;
    int max_key_flip = 0;

    for (int bit = 0; bit < 64; ++bit) {
        uint64_t mod_key = base_key ^ (1ULL << bit);
        DES_KeySchedule mod_ks;
        des_key_schedule_init(&mod_ks, mod_key);
        uint64_t mod_ct = des_process_block(base_pt, &mod_ks, 0);
        int dist = hamming_distance_u64(base_ct, mod_ct);
        sum_key_flip += dist;
        if (dist < min_key_flip) min_key_flip = dist;
        if (dist > max_key_flip) max_key_flip = dist;
    }

    uint64_t sample_pt_ct = des_process_block(base_pt ^ (1ULL << 0), &base_ks, 0);
    DES_KeySchedule sample_key_ks;
    des_key_schedule_init(&sample_key_ks, base_key ^ (1ULL << 0));
    uint64_t sample_key_ct = des_process_block(base_pt, &sample_key_ks, 0);

    double avg_pt_bits = (double)sum_pt_flip / 64.0;
    double avg_key_bits = (double)sum_key_flip / 64.0;

    printf("\n=== Исследование лавинного эффекта (64 однобитовые инверсии) ===\n");
    printf("Базовый открытый блок:     0x%016llX\n", (unsigned long long)base_pt);
    printf("Базовый ключ:              0x%016llX\n", (unsigned long long)base_key);
    printf("Базовый шифротекст:        0x%016llX\n\n", (unsigned long long)base_ct);

    printf("1) Изменение 1 бита открытого текста (пример: младший бит):\n");
    printf("   Новый шифротекст:       0x%016llX (изменилось %d из 64 бит)\n",
           (unsigned long long)sample_pt_ct, hamming_distance_u64(base_ct, sample_pt_ct));
    printf("   По всем 64 битам:       среднее = %.2f бит (%.1f%%), мин = %d, макс = %d\n\n",
           avg_pt_bits, (avg_pt_bits / 64.0) * 100.0, min_pt_flip, max_pt_flip);

    printf("2) Изменение 1 бита ключа (пример: младший бит):\n");
    printf("   Новый шифротекст:       0x%016llX (изменилось %d из 64 бит)\n",
           (unsigned long long)sample_key_ct, hamming_distance_u64(base_ct, sample_key_ct));
    printf("   По всем 64 битам:       среднее = %.2f бит (%.1f%%), мин = %d, макс = %d\n",
           avg_key_bits, (avg_key_bits / 64.0) * 100.0, min_key_flip, max_key_flip);
}

static void run_modes_comparison(void) {
    /* Три одинаковых 8-байтных блока открытого текста (24 байта) */
    const char *sample_text = "BLOCK_01BLOCK_01BLOCK_01";
    size_t pt_len = strlen(sample_text);
    uint64_t key64 = 0x133457799BBCDFF1ULL;
    uint64_t iv64  = 0x1234567890ABCDEFULL;

    uint8_t *ecb_ct = NULL;
    uint8_t *cbc_ct = NULL;
    size_t ecb_len = 0;
    size_t cbc_len = 0;

    if (des_encrypt_buffer((const uint8_t *)sample_text, pt_len, key64,
                           DES_MODE_ECB, 0ULL, &ecb_ct, &ecb_len) != 0 ||
        des_encrypt_buffer((const uint8_t *)sample_text, pt_len, key64,
                           DES_MODE_CBC, iv64, &cbc_ct, &cbc_len) != 0) {
        fprintf(stderr, "Ошибка при сравнении режимов.\n");
        free(ecb_ct);
        free(cbc_ct);
        return;
    }

    printf("\n=== Сравнение режимов шифрования ECB и CBC ===\n");
    printf("Исходный текст (24 байта): %s\n", sample_text);
    printf("Ключ:                      0x%016llX\n", (unsigned long long)key64);
    printf("IV (для CBC):              0x%016llX\n\n", (unsigned long long)iv64);

    print_hex_line("Шифротекст ECB (блоки):", ecb_ct, ecb_len);
    print_hex_line("Шифротекст CBC (блоки):", cbc_ct, cbc_len);

    int ecb_b1_eq_b2 = (memcmp(ecb_ct, ecb_ct + 8, 8) == 0);
    int cbc_b1_eq_b2 = (memcmp(cbc_ct, cbc_ct + 8, 8) == 0);
    printf("\nСовпадение 1-го и 2-го блоков шифротекста:\n");
    printf("  ECB: %s (одинаковые блоки текста дают идентичные блоки шифра)\n",
           ecb_b1_eq_b2 ? "ДА" : "НЕТ");
    printf("  CBC: %s (благодаря сцеплению с предыдущим блоком/IV)\n",
           cbc_b1_eq_b2 ? "ДА" : "НЕТ");

    /* Имитация повреждения 1 бита в середине 1-го блока шифротекста */
    uint8_t *ecb_corrupted = (uint8_t *)malloc(ecb_len);
    uint8_t *cbc_corrupted = (uint8_t *)malloc(cbc_len);
    if (!ecb_corrupted || !cbc_corrupted) {
        free(ecb_ct);
        free(cbc_ct);
        free(ecb_corrupted);
        free(cbc_corrupted);
        return;
    }

    memcpy(ecb_corrupted, ecb_ct, ecb_len);
    memcpy(cbc_corrupted, cbc_ct, cbc_len);
    ecb_corrupted[3] ^= 0x01U;
    cbc_corrupted[3] ^= 0x01U;

    uint8_t *ecb_dec = NULL;
    uint8_t *cbc_dec = NULL;
    size_t ecb_dec_len = 0;
    size_t cbc_dec_len = 0;

    des_decrypt_buffer(ecb_corrupted, ecb_len, key64, DES_MODE_ECB, 0ULL, &ecb_dec, &ecb_dec_len);
    des_decrypt_buffer(cbc_corrupted, cbc_len, key64, DES_MODE_CBC, iv64, &cbc_dec, &cbc_dec_len);

    printf("\nВлияние инверсии 1 бита в 1-м блоке шифротекста при расшифровании:\n");
    if (ecb_dec && ecb_dec_len >= 16) {
        printf("  ECB -> 1-й блок: \"%.8s\" | 2-й блок: \"%.8s\" (задет только 1-й блок)\n",
               (char *)ecb_dec, (char *)(ecb_dec + 8));
    }
    if (cbc_dec && cbc_dec_len >= 16) {
        printf("  CBC -> 1-й блок: \"%.8s\" | 2-й блок: \"%.8s\" (1-й блок искажён, во 2-м сдвинут 1 бит)\n",
               (char *)cbc_dec, (char *)(cbc_dec + 8));
    }

    free(ecb_ct);
    free(cbc_ct);
    free(ecb_corrupted);
    free(cbc_corrupted);
    free(ecb_dec);
    free(cbc_dec);
}

static void print_usage(const char *prog) {
    fprintf(stderr,
            "Использование:\n"
            "  %s --nist\n"
            "  %s --avalanche\n"
            "  %s --modes\n"
            "  %s -e <файл_или_каталог> [доп_файлы_или_каталоги...] -o <выходной_файл> -k <ключ_HEX16_или_пароль> [-m ECB|CBC]\n"
            "  %s -d <зашифрованный_файл> -o <выходной_файл_или_каталог> -k <ключ_HEX16_или_пароль>\n",
            prog, prog, prog, prog, prog);
}

int main(int argc, char **argv) {
    if (argc == 2) {
        if (strcmp(argv[1], "--nist") == 0) {
            return run_nist_test();
        }
        if (strcmp(argv[1], "--avalanche") == 0) {
            run_avalanche_study();
            return 0;
        }
        if (strcmp(argv[1], "--modes") == 0) {
            run_modes_comparison();
            return 0;
        }
    }

    if (argc < 2) {
        print_usage(argv[0]);
        return 1;
    }

    int decrypt_flag = -1;
    const char *out_path = NULL;
    const char *key_input = NULL;
    DES_Mode mode = DES_MODE_CBC;
    char **inputs = (char **)calloc((size_t)argc, sizeof(char *));
    int input_count = 0;

    if (!inputs) return 1;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "-e") == 0) {
            decrypt_flag = 0;
        } else if (strcmp(argv[i], "-d") == 0) {
            decrypt_flag = 1;
        } else if (strcmp(argv[i], "-o") == 0 && i + 1 < argc) {
            out_path = argv[++i];
        } else if (strcmp(argv[i], "-k") == 0 && i + 1 < argc) {
            key_input = argv[++i];
        } else if (strcmp(argv[i], "-m") == 0 && i + 1 < argc) {
            ++i;
            if (strcmp(argv[i], "ECB") == 0 || strcmp(argv[i], "ecb") == 0) {
                mode = DES_MODE_ECB;
            } else if (strcmp(argv[i], "CBC") == 0 || strcmp(argv[i], "cbc") == 0) {
                mode = DES_MODE_CBC;
            } else {
                fprintf(stderr, "Неизвестный режим: %s\n", argv[i]);
                free(inputs);
                return 1;
            }
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "Неизвестный параметр: %s\n", argv[i]);
            free(inputs);
            print_usage(argv[0]);
            return 1;
        } else {
            inputs[input_count++] = argv[i];
        }
    }

    if (decrypt_flag < 0 || !out_path || !key_input || input_count < 1) {
        free(inputs);
        print_usage(argv[0]);
        return 1;
    }

    int rc = 0;
    if (decrypt_flag == 0) {
        rc = run_encrypt_inputs(input_count, inputs, out_path, key_input, mode);
    } else {
        if (input_count != 1) {
            fprintf(stderr, "При расшифровании укажите один входной контейнер.\n");
            rc = -1;
        } else {
            rc = run_decrypt_to_target(inputs[0], out_path, key_input);
        }
    }

    free(inputs);
    return (rc == 0) ? 0 : 1;
}
