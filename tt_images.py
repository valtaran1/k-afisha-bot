"""Копии афиш для TikTok: запускается при публикации сайта (k-afisha/k-afisha.github.io → deploy.yml).

Бот пишет в docs/tiktok.json очередь [{"mid": номер поста, "img": адрес официальной афиши}].
Скрипт скачивает каждую афишу и кладёт в <папка сайта>/tt/<mid>.jpg:
формат JPEG и размер не больше 1080p — так требует TikTok. Сама картинка не меняется
(никакой обрезки и генерации — только формат и уменьшение до допустимого размера).
Запуск: python tt_images.py site   (нужен Pillow: pip install pillow)
"""
import io
import json
import os
import sys
import urllib.request

from PIL import Image

UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                    "(KHTML, like Gecko) Chrome/124.0 Safari/537.36"}


def main(site):
    try:
        with open(os.path.join(site, "tiktok.json"), encoding="utf-8") as f:
            queue = json.load(f)
    except (OSError, ValueError):
        queue = []
    out_dir = os.path.join(site, "tt")
    os.makedirs(out_dir, exist_ok=True)
    done = 0
    for item in queue:
        mid, url = item.get("mid"), item.get("img")
        if not mid or not url:
            continue
        try:
            req = urllib.request.Request(url, headers=UA)
            with urllib.request.urlopen(req, timeout=30) as r:
                raw = r.read(25_000_000)
            im = Image.open(io.BytesIO(raw))
            im = im.convert("RGB")
            w, h = im.size
            box = (1080, 1920) if h >= w else (1920, 1080)
            im.thumbnail(box, Image.LANCZOS)
            im.save(os.path.join(out_dir, f"{int(mid)}.jpg"), "JPEG", quality=90, optimize=True)
            done += 1
        except Exception as e:
            print(f"афиша {mid}: {e}")
    print(f"Копий афиш для TikTok: {done} из {len(queue)}")


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "site")
